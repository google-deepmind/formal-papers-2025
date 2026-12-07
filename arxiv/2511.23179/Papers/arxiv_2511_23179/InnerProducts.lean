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
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Sawtooth $L^2(0, 1)$ Inner Products and Gram Spectra

Direct Chinese-remainder-theorem evaluation of all $L^2(0, 1)$ inner products among the functions
in $\mathcal{R}_1 = \{1\} \cup \{\sqrt{3}\,\mathcal{C}_k, \sqrt{3}\,\mathcal{S}_k : k \in
\mathbb{N}^+\}$, together with the isospectrality of the truncated Gram matrices
$G_N^{\mathcal{C}}$ and $G_N^{\mathcal{S}}$ under standard Lean axioms.

## Main declarations

- `inner_calCLp_eq_integral`, `inner_calSLp_eq_integral`, `inner_calCLp_calSLp_eq_integral`,
  `inner_oneLp1D_calCLp`, `inner_oneLp1D_calSLp`: interval-integral formulas and mean-zero
  orthogonality in $L^2(0, 1)$.
- `kubertSum_calC_even`, `kubertSum_calC_odd`, `inner_calCLp_coprime_factor`, `oddModFourSign`,
  `dyadicOddSign`, `calS_odd_mul`, `inner_calSLp_eq_dyadicOddSign_mul`: Kubert sums, Chinese
  remainder theorem factorization, and exact dyadic sign law.
- `lem21_calC_calS_orthog`, `lem21_diff_two_pow`, `lem21_same_two_pow_calC`,
  `lem21_same_two_pow_abs_calS`, `lem21_same_two_pow_calS_neg_iff`, `lem21`: closed-form inner
  product formulas and negativity criterion.
- `gramC`, `gramS`, `dyadicIndexSet`, `gramBlockC`, `gramBlockS`, `diagSignBlock`, `diagSign`,
  `gramS_eq_conj_gramC`, `charpoly_gramC_eq_charpoly_gramS`,
  `eigenvalues_gramC_eq_eigenvalues_gramS`, `spectrum_gramC_eq_spectrum_gramS`: dyadic Gram
  blocks, involutive diagonal conjugation, and spectral equality.
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2511_23179

noncomputable section

/-! ### 1. Integral Bridges and Mean-Zero Orthogonality in $L^2(0, 1)$ -/

section IntegralBridges

private lemma inner_lp_eq_intervalIntegral {f g : Lp ℝ 2 unitIooMeasure} {F G : ℝ → ℝ}
    (hf : ⇑f =ᵐ[unitIooMeasure] F) (hg : ⇑g =ᵐ[unitIooMeasure] G) :
    ⟪f, g⟫_ℝ = ∫ x in (0 : ℝ)..1, F x * G x := by
  rw [L2.inner_def, intervalIntegral_eq_integral_unitIoo]; refine integral_congr_ae ?_
  filter_upwards [hf, hg] with x hfx hgx; simp [hfx, hgx, mul_comm]

/-- Interval-integral formula for $\langle \mathcal{C}_j, \mathcal{C}_k \rangle_{L^2(0,1)}$. -/
lemma inner_calCLp_eq_integral (j k : ℕ+) :
    ⟪calCLp 2 j, calCLp 2 k⟫_ℝ = ∫ x in (0 : ℝ)..1, calCDilate j x * calCDilate k x :=
  inner_lp_eq_intervalIntegral (coeFn_calCLp 2 j) (coeFn_calCLp 2 k)

/-- Interval-integral formula for $\langle \mathcal{S}_j, \mathcal{S}_k \rangle_{L^2(0,1)}$. -/
lemma inner_calSLp_eq_integral (j k : ℕ+) :
    ⟪calSLp 2 j, calSLp 2 k⟫_ℝ = ∫ x in (0 : ℝ)..1, calSDilate j x * calSDilate k x :=
  inner_lp_eq_intervalIntegral (coeFn_calSLp 2 j) (coeFn_calSLp 2 k)

/-- Interval-integral formula for $\langle \mathcal{C}_j, \mathcal{S}_k \rangle_{L^2(0,1)}$. -/
lemma inner_calCLp_calSLp_eq_integral (j k : ℕ+) :
    ⟪calCLp 2 j, calSLp 2 k⟫_ℝ = ∫ x in (0 : ℝ)..1, calCDilate j x * calSDilate k x :=
  inner_lp_eq_intervalIntegral (coeFn_calCLp 2 j) (coeFn_calSLp 2 k)

private lemma intervalIntegral_zero_one_eq_zero_of_one_sub_neg {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, f (1 - x) = -f x) : ∫ x in (0 : ℝ)..1, f x = 0 := by
  have hsub : ∫ x in (0 : ℝ)..1, f (1 - x) = ∫ x in (0 : ℝ)..1, f x := by simp
  have hneg : ∫ x in (0 : ℝ)..1, f (1 - x) = -(∫ x in (0 : ℝ)..1, f x) := by
    simp_rw [hf, intervalIntegral.integral_neg]
  linarith

private lemma intervalIntegral_comp_nat_mul_of_periodic {φ : ℝ → ℝ} (hcont : Continuous φ)
    (hper : Function.Periodic φ 1) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ∫ x in (0 : ℝ)..1, φ ((ℓ : ℝ) * x) = ∫ y in (0 : ℝ)..1, φ y := by
  have hℓ0 : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
  rw [intervalIntegral.integral_comp_mul_left φ hℓ0, mul_zero, mul_one, smul_eq_mul]
  have hadj : (∑ m ∈ Finset.range ℓ, ∫ y in (m : ℝ)..((m + 1 : ℕ) : ℝ), φ y) =
      ∫ y in (0 : ℝ)..(ℓ : ℝ), φ y := by
    simpa using intervalIntegral.sum_integral_adjacent_intervals (a := fun m : ℕ ↦ (m : ℝ))
      (n := ℓ) (μ := volume) fun m _ ↦ hcont.intervalIntegrable _ _
  have hterm : ∀ m : ℕ, ∫ y in (m : ℝ)..((m + 1 : ℕ) : ℝ), φ y = ∫ y in (0 : ℝ)..1, φ y :=
    fun m ↦ by simpa [Nat.cast_add] using hper.intervalIntegral_add_eq (m : ℝ) 0
  rw [← hadj]; simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    inv_mul_cancel_left₀ hℓ0]

private lemma periodic_calC : Function.Periodic calC 1 := fun x ↦ by simpa using calC_periodic 1 x

/-- Orthogonality of the constant function $1$ and $\mathcal{C}_k$ in $L^2(0, 1)$. -/
lemma inner_oneLp1D_calCLp (k : ℕ+) : ⟪oneLp1D 2, calCLp 2 k⟫_ℝ = 0 := by
  rw [inner_lp_eq_intervalIntegral (coeFn_oneLp1D 2) (coeFn_calCLp 2 k)]
  simp only [one_mul, calCDilate_apply]
  rw [intervalIntegral_comp_nat_mul_of_periodic continuous_calC periodic_calC k.pos,
    ← intervalIntegral.integral_add_adjacent_intervals (b := (1 / 2 : ℝ))
      (continuous_calC.intervalIntegrable _ _) (continuous_calC.intervalIntegrable _ _)]
  have hhalf : ∫ y in (1 / 2 : ℝ)..1, calC y = -(∫ y in (0 : ℝ)..(1 / 2), calC y) := by
    have hcomp := intervalIntegral.integral_comp_add_right calC (1 / 2 : ℝ) (a := (0 : ℝ))
      (b := 1 / 2)
    rw [show (0 : ℝ) + 1 / 2 = 1 / 2 by ring, show (1 / 2 : ℝ) + 1 / 2 = 1 by ring] at hcomp
    rw [← hcomp]; simp_rw [calC_add_half, intervalIntegral.integral_neg]
  linarith

/-- Orthogonality of the constant function $1$ and $\mathcal{S}_k$ in $L^2(0, 1)$. -/
lemma inner_oneLp1D_calSLp (k : ℕ+) : ⟪oneLp1D 2, calSLp 2 k⟫_ℝ = 0 := by
  rw [inner_lp_eq_intervalIntegral (coeFn_oneLp1D 2) (coeFn_calSLp 2 k)]
  exact intervalIntegral_zero_one_eq_zero_of_one_sub_neg fun x ↦ by
    rw [one_mul, one_mul, calSDilate_one_sub]

end IntegralBridges

/-! ### 2. Direct Chinese-Remainder-Theorem Computation of Inner Products -/

section CRTInnerProducts

/-- Reflection orthogonality $\langle \mathcal{C}_j, \mathcal{S}_k \rangle_{L^2(0,1)} = 0$. -/
lemma lem21_inner_calC_calS (j k : ℕ+) : ⟪calCLp 2 j, calSLp 2 k⟫_ℝ = 0 := by
  rw [inner_calCLp_calSLp_eq_integral]
  exact intervalIntegral_zero_one_eq_zero_of_one_sub_neg fun x ↦ by
    rw [calCDilate_one_sub, calSDilate_one_sub, mul_neg]

private lemma integral_dilate_mul_left {φ : ℝ → ℝ} (hφc : Continuous φ)
    (hφp : ∀ m : ℤ, ∀ x : ℝ, φ (x + m) = φ x) {ℓ : ℕ} (hℓ : 0 < ℓ) {j k J K : ℕ+}
    (hj : (j : ℕ) = ℓ * (J : ℕ)) (hk : (k : ℕ) = ℓ * (K : ℕ)) :
    ∫ x in (0 : ℝ)..1, φ ((j : ℝ) * x) * φ ((k : ℝ) * x) =
      ∫ y in (0 : ℝ)..1, φ ((J : ℝ) * y) * φ ((K : ℝ) * y) := by
  have hjr : (j : ℝ) = (ℓ : ℝ) * (J : ℝ) := by exact_mod_cast hj
  have hkr : (k : ℝ) = (ℓ : ℝ) * (K : ℝ) := by exact_mod_cast hk
  let ψ : ℝ → ℝ := fun y ↦ φ ((J : ℝ) * y) * φ ((K : ℝ) * y)
  have hcont : Continuous ψ :=
    (hφc.comp (continuous_const.mul continuous_id)).mul
      (hφc.comp (continuous_const.mul continuous_id))
  have hper : Function.Periodic ψ 1 := fun y ↦ by
    simp only [ψ]
    rw [show (J : ℝ) * (y + 1) = (J : ℝ) * y + ((J : ℤ) : ℝ) by push_cast; ring,
      show (K : ℝ) * (y + 1) = (K : ℝ) * y + ((K : ℤ) : ℝ) by push_cast; ring, hφp, hφp]
  rw [show (fun x : ℝ ↦ φ ((j : ℝ) * x) * φ ((k : ℝ) * x)) = fun x ↦ ψ ((ℓ : ℝ) * x) by
    ext x; simp only [ψ, hjr, hkr]; congr 1 <;> congr 1 <;> ring,
    intervalIntegral_comp_nat_mul_of_periodic hcont hper hℓ]

/-- Coprime dilation reduction for $\mathcal{C}$ upon dividing both indices by $\gcd(j, k)$. -/
lemma inner_calCLp_div_gcd (j k : ℕ+) :
    ⟪calCLp 2 j, calCLp 2 k⟫_ℝ =
      ⟪calCLp 2 ⟨(j : ℕ) / Nat.gcd (j : ℕ) (k : ℕ),
          Nat.div_pos (Nat.le_of_dvd j.pos (Nat.gcd_dvd_left _ _))
            (Nat.gcd_pos_of_pos_left _ j.pos)⟩,
        calCLp 2 ⟨(k : ℕ) / Nat.gcd (j : ℕ) (k : ℕ),
          Nat.div_pos (Nat.le_of_dvd k.pos (Nat.gcd_dvd_right _ _))
            (Nat.gcd_pos_of_pos_left _ j.pos)⟩⟫_ℝ := by
  set J : ℕ+ := ⟨(j : ℕ) / Nat.gcd (j : ℕ) (k : ℕ),
    Nat.div_pos (Nat.le_of_dvd j.pos (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ j.pos)⟩
  set K : ℕ+ := ⟨(k : ℕ) / Nat.gcd (j : ℕ) (k : ℕ),
    Nat.div_pos (Nat.le_of_dvd k.pos (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_left _ j.pos)⟩
  rw [inner_calCLp_eq_integral j k, inner_calCLp_eq_integral J K]; simp only [calCDilate_apply]
  exact integral_dilate_mul_left continuous_calC calC_periodic (Nat.gcd_pos_of_pos_left _ j.pos)
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm

/-- Coprime dilation reduction for $\mathcal{S}$ upon dividing both indices by $\gcd(j, k)$. -/
lemma inner_calSLp_div_gcd (j k : ℕ+) :
    ⟪calSLp 2 j, calSLp 2 k⟫_ℝ =
      ⟪calSLp 2 ⟨(j : ℕ) / Nat.gcd (j : ℕ) (k : ℕ),
          Nat.div_pos (Nat.le_of_dvd j.pos (Nat.gcd_dvd_left _ _))
            (Nat.gcd_pos_of_pos_left _ j.pos)⟩,
        calSLp 2 ⟨(k : ℕ) / Nat.gcd (j : ℕ) (k : ℕ),
          Nat.div_pos (Nat.le_of_dvd k.pos (Nat.gcd_dvd_right _ _))
            (Nat.gcd_pos_of_pos_left _ j.pos)⟩⟫_ℝ := by
  set J : ℕ+ := ⟨(j : ℕ) / Nat.gcd (j : ℕ) (k : ℕ),
    Nat.div_pos (Nat.le_of_dvd j.pos (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ j.pos)⟩
  set K : ℕ+ := ⟨(k : ℕ) / Nat.gcd (j : ℕ) (k : ℕ),
    Nat.div_pos (Nat.le_of_dvd k.pos (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_left _ j.pos)⟩
  rw [inner_calSLp_eq_integral j k, inner_calSLp_eq_integral J K]; simp only [calSDilate_apply]
  exact integral_dilate_mul_left continuous_calS calS_periodic (Nat.gcd_pos_of_pos_left _ j.pos)
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm

private lemma kubertSum_even_of_add_half {φ : ℝ → ℝ} (hflip : ∀ t : ℝ, φ (t + 1 / 2) = -φ t)
    {J : ℕ} (hJ : Even J) (z : ℝ) :
    ∑ a ∈ Finset.range J, φ (((a : ℝ) + z) / (J : ℝ)) = 0 := by
  rcases eq_or_ne J 0 with rfl | hJ0
  · simp
  obtain ⟨m, rfl⟩ := hJ
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_range_add, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [show (((m + a : ℕ) : ℝ) + z) / ((m + m : ℕ) : ℝ) =
    (((a : ℝ) + z) / ((m + m : ℕ) : ℝ)) + 1 / 2 by push_cast; field_simp; ring, hflip]; ring

/-- Vanishing of the finite Kubert sum of $\mathcal{C}$ for even $J$. -/
lemma kubertSum_calC_even {J : ℕ} (hJ : Even J) (z : ℝ) :
    ∑ a ∈ Finset.range J, calC (((a : ℝ) + z) / (J : ℝ)) = 0 :=
  kubertSum_even_of_add_half calC_add_half hJ z

private lemma kubertSum_calS_even {J : ℕ} (hJ : Even J) (z : ℝ) :
    ∑ a ∈ Finset.range J, calS (((a : ℝ) + z) / (J : ℝ)) = 0 :=
  kubertSum_even_of_add_half calS_add_half hJ z

private lemma calC_of_lt_half {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : calC t = 1 - 4 * t := by
  rw [calC_eq_Icc ⟨h0, by linarith⟩, abs_of_nonpos (by linarith)]; ring

private lemma calC_of_ge_half {t : ℝ} (h0 : 1 / 2 ≤ t) (h1 : t ≤ 1) : calC t = 4 * t - 3 := by
  rw [calC_eq_Icc ⟨by linarith, h1⟩, abs_of_nonneg (by linarith)]; ring

private lemma kubertPair_calC {m : ℕ} {u : ℝ} (hu0 : 1 / 2 ≤ u) (hu1 : u ≤ (m : ℝ) + 1 / 2) :
    calC (u / ((2 * m + 1 : ℕ) : ℝ)) + calC ((u + (m : ℝ)) / ((2 * m + 1 : ℕ) : ℝ)) =
      -2 / ((2 * m + 1 : ℕ) : ℝ) := by
  set Jr : ℝ := ((2 * m + 1 : ℕ) : ℝ)
  have hJr_val : Jr = 2 * (m : ℝ) + 1 := by simp [Jr]
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hJr_pos : 0 < Jr := by linarith
  rw [calC_of_lt_half (div_nonneg (by linarith) hJr_pos.le)
      ((div_le_iff₀ hJr_pos).mpr (by linarith)),
    calC_of_ge_half ((le_div_iff₀ hJr_pos).mpr (by linarith))
      ((div_le_iff₀ hJr_pos).mpr (by linarith)), hJr_val]
  field_simp [hJr_pos.ne']; ring

/-- Finite Kubert sum of $\mathcal{C}$ for odd $J$ on $[0, 1 / 2)$. -/
lemma kubertSum_calC_odd_lt_half {J : ℕ} (hJ : Odd J) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1 / 2) :
    ∑ a ∈ Finset.range J, calC (((a : ℝ) + z) / (J : ℝ)) = (1 - 4 * z) / (J : ℝ) := by
  obtain ⟨m, rfl⟩ := hJ
  set Jr : ℝ := ((2 * m + 1 : ℕ) : ℝ); have hJr_val : Jr = 2 * (m : ℝ) + 1 := by simp [Jr]
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; have hJr_pos : 0 < Jr := by linarith
  rw [Finset.sum_range_succ', show 2 * m = m + m by omega, Finset.sum_range_add,
    ← Finset.sum_add_distrib]
  have hf0 : calC ((((0 : ℕ) : ℝ) + z) / Jr) = 1 - 4 * (z / Jr) := by
    simpa using calC_of_lt_half (div_nonneg hz0 hJr_pos.le)
      ((div_le_iff₀ hJr_pos).mpr (by linarith))
  have hpair : ∀ b ∈ Finset.range m,
      calC ((((b + 1 : ℕ) : ℝ) + z) / Jr) + calC ((((m + b + 1 : ℕ) : ℝ) + z) / Jr) =
        -2 / Jr := fun b hb ↦ by
    have hb_lt : (b : ℝ) + 1 ≤ (m : ℝ) :=
      by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hb)
    have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    simpa only [Jr, Nat.cast_add, Nat.cast_one,
      show (m : ℝ) + (b : ℝ) + 1 + z = (b : ℝ) + 1 + z + (m : ℝ) by ring] using
      kubertPair_calC (m := m) (u := (b : ℝ) + 1 + z) (by linarith) (by linarith)
  rw [Finset.sum_congr rfl hpair, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hf0]
  change (m : ℝ) * (-2 / Jr) + (1 - 4 * (z / Jr)) = (1 - 4 * z) / Jr
  rw [hJr_val]; field_simp [hJr_pos.ne']; ring

/-- Finite Kubert sum of $\mathcal{C}$ for odd $J$ on $[1 / 2, 1)$. -/
lemma kubertSum_calC_odd_ge_half {J : ℕ} (hJ : Odd J) {z : ℝ} (hz0 : 1 / 2 ≤ z) (hz1 : z < 1) :
    ∑ a ∈ Finset.range J, calC (((a : ℝ) + z) / (J : ℝ)) = (4 * z - 3) / (J : ℝ) := by
  obtain ⟨m, rfl⟩ := hJ
  set Jr : ℝ := ((2 * m + 1 : ℕ) : ℝ); have hJr_val : Jr = 2 * (m : ℝ) + 1 := by simp [Jr]
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; have hJr_pos : 0 < Jr := by linarith
  rw [Finset.sum_range_succ, show 2 * m = m + m by omega, Finset.sum_range_add,
    ← Finset.sum_add_distrib]
  have htop : calC ((((m + m : ℕ) : ℝ) + z) / Jr) = 4 * ((2 * (m : ℝ) + z) / Jr) - 3 := by
    rw [calC_of_ge_half ((le_div_iff₀ hJr_pos).mpr (by push_cast; linarith))
      ((div_le_iff₀ hJr_pos).mpr (by push_cast; linarith))]; push_cast; ring
  have hpair : ∀ b ∈ Finset.range m,
      calC (((b : ℝ) + z) / Jr) + calC ((((m + b : ℕ) : ℝ) + z) / Jr) = -2 / Jr := fun b hb ↦ by
    have hb_lt : (b : ℝ) + 1 ≤ (m : ℝ) :=
      by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hb)
    have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    simpa only [Jr, Nat.cast_add, show (m : ℝ) + (b : ℝ) + z = (b : ℝ) + z + (m : ℝ) by ring]
      using kubertPair_calC (m := m) (u := (b : ℝ) + z) (by linarith) (by linarith)
  rw [Finset.sum_congr rfl hpair, Finset.sum_const, Finset.card_range, nsmul_eq_mul, htop]
  change (m : ℝ) * (-2 / Jr) + (4 * ((2 * (m : ℝ) + z) / Jr) - 3) = (4 * z - 3) / Jr
  rw [hJr_val]; field_simp [hJr_pos.ne']; ring

/-- Kubert distribution identity $\sum_{a=0}^{J-1} \mathcal{C}((a + z) / J) = \mathcal{C}(z) / J$
for odd $J$ on $[0, 1)$. -/
lemma kubertSum_calC_odd {J : ℕ} (hJ : Odd J) {z : ℝ} (hz : z ∈ Set.Ico (0 : ℝ) 1) :
    ∑ a ∈ Finset.range J, calC (((a : ℝ) + z) / (J : ℝ)) = calC z / (J : ℝ) := by
  by_cases hhalf : z < 1 / 2
  · rw [kubertSum_calC_odd_lt_half hJ hz.1 hhalf, calC_of_lt_half hz.1 hhalf.le]
  · rw [kubertSum_calC_odd_ge_half hJ (not_lt.mp hhalf) hz.2,
      calC_of_ge_half (not_lt.mp hhalf) hz.2.le]

private def finEquivZMod (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun i := (i.val : ZMod n)
  invFun x := ⟨x.val, x.val_lt⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  right_inv x := ZMod.natCast_zmod_val x

private lemma sum_range_mul_mod_coprime {J K : ℕ} (hJ : 0 < J) (hK : 0 < K)
    (hcop : Nat.Coprime J K) (Φ : ℕ → ℕ → ℝ) :
    ∑ m ∈ Finset.range (J * K), Φ (m % J) (m % K) =
      ∑ a ∈ Finset.range J, ∑ b ∈ Finset.range K, Φ a b := by
  have : NeZero J := ⟨hJ.ne'⟩; have : NeZero K := ⟨hK.ne'⟩
  have : NeZero (J * K) := ⟨Nat.mul_ne_zero hJ.ne' hK.ne'⟩
  let e : Fin (J * K) ≃ Fin J × Fin K :=
    (finEquivZMod (J * K)).trans ((ZMod.chineseRemainder hcop).toEquiv.trans
      (Equiv.prodCongr (finEquivZMod J).symm (finEquivZMod K).symm))
  have he : ∀ i : Fin (J * K), (e i).1.val = i.val % J ∧ (e i).2.val = i.val % K := fun i ↦ by
    simp only [e, finEquivZMod, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst,
      Prod.map_snd, RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, Equiv.coe_fn_mk,
      Equiv.coe_fn_symm_mk, map_natCast, Prod.fst_natCast, Prod.snd_natCast]
    exact ⟨ZMod.val_natCast J i.val, ZMod.val_natCast K i.val⟩
  rw [Finset.sum_range]; simp_rw [← fun i ↦ (he i).1, ← fun i ↦ (he i).2]
  rw [Fintype.sum_equiv e _ (fun p : Fin J × Fin K ↦ Φ p.1.val p.2.val) fun _ ↦ rfl,
    Fintype.sum_prod_type]
  simp_rw [← Finset.sum_range]
  exact (Finset.sum_range fun a ↦ ∑ b ∈ Finset.range K, Φ a b).symm

private lemma intervalIntegral_sum_range (M : ℕ) {f : ℕ → ℝ → ℝ}
    (hf : ∀ m : ℕ, Continuous (f m)) :
    (∑ m ∈ Finset.range M, ∫ z in (0 : ℝ)..1, f m z) =
      ∫ z in (0 : ℝ)..1, ∑ m ∈ Finset.range M, f m z := by
  induction M with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    rw [ih, ← intervalIntegral.integral_add
      ((continuous_finsetSum _ fun m _ ↦ hf m).intervalIntegrable _ _)
      ((hf n).intervalIntegrable _ _)]

private lemma crt_integral_factor {φ : ℝ → ℝ} (hφc : Continuous φ)
    (hφp : ∀ k : ℤ, ∀ x : ℝ, φ (x + k) = φ x)
    {J K : ℕ+} (hcop : Nat.Coprime (J : ℕ) (K : ℕ)) :
    ∫ x in (0 : ℝ)..1, φ ((J : ℝ) * x) * φ ((K : ℝ) * x) =
      ((J : ℝ) * (K : ℝ))⁻¹ *
        ∫ z in (0 : ℝ)..1,
          (∑ a ∈ Finset.range (J : ℕ), φ (((a : ℝ) + z) / (J : ℝ))) *
            (∑ b ∈ Finset.range (K : ℕ), φ (((b : ℝ) + z) / (K : ℝ))) := by
  set M : ℕ := (J : ℕ) * (K : ℕ)
  have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr J.ne_zero
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr K.ne_zero
  have hM0 : (M : ℝ) ≠ 0 := by simp [M, hJ0, hK0]
  let g : ℝ → ℝ := fun y ↦ φ (y / (K : ℝ)) * φ (y / (J : ℝ))
  have hgc : Continuous g :=
    (hφc.comp (continuous_id.div_const _)).mul (hφc.comp (continuous_id.div_const _))
  have hrewrite : (fun x : ℝ ↦ φ ((J : ℝ) * x) * φ ((K : ℝ) * x)) =
      fun x : ℝ ↦ g ((M : ℝ) * x) := by
    ext x; simp only [g, M, Nat.cast_mul]; congr 2 <;> field_simp [hJ0, hK0]
  rw [hrewrite, intervalIntegral.integral_comp_mul_left g hM0, mul_zero, mul_one, smul_eq_mul,
    show ((M : ℝ))⁻¹ = ((J : ℝ) * (K : ℝ))⁻¹ by simp [M]]
  congr 1
  have hadj : (∑ m ∈ Finset.range M, ∫ y in (m : ℝ)..((m + 1 : ℕ) : ℝ), g y) =
      ∫ y in (0 : ℝ)..(M : ℝ), g y := by
    simpa using intervalIntegral.sum_integral_adjacent_intervals (a := fun m : ℕ ↦ (m : ℝ))
      (n := M) (μ := volume) fun m _ ↦ hgc.intervalIntegrable _ _
  have hm_div : ∀ (m d : ℕ), (d : ℝ) ≠ 0 → ∀ z : ℝ,
      ((m : ℝ) + z) / (d : ℝ) = (((m % d : ℕ) : ℝ) + z) / (d : ℝ) + (((m / d : ℕ) : ℤ) : ℝ) :=
    fun m d hd z ↦ by
      have hdiv : (m : ℝ) = (d : ℝ) * ((m / d : ℕ) : ℝ) + ((m % d : ℕ) : ℝ) :=
        by exact_mod_cast (Nat.div_add_mod m d).symm
      rw [hdiv, Int.cast_natCast]; field_simp [hd]; ring
  have hshift : ∀ m : ℕ, ∫ y in (m : ℝ)..((m + 1 : ℕ) : ℝ), g y =
      ∫ z in (0 : ℝ)..1,
        φ ((((m % (J : ℕ) : ℕ) : ℝ) + z) / (J : ℝ)) *
          φ ((((m % (K : ℕ) : ℕ) : ℝ) + z) / (K : ℝ)) := fun m ↦ by
    have hcomp := intervalIntegral.integral_comp_add_left g (m : ℝ) (a := (0 : ℝ)) (b := 1)
    rw [add_zero, show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring] at hcomp
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun z _ ↦ by
      simp only [g]; rw [hm_div m K hK0 z, hm_div m J hJ0 z, hφp, hφp, mul_comm]
  rw [← hadj]; simp_rw [hshift]
  rw [intervalIntegral_sum_range M
    (f := fun m z ↦ φ ((((m % (J : ℕ) : ℕ) : ℝ) + z) / (J : ℝ)) *
      φ ((((m % (K : ℕ) : ℕ) : ℝ) + z) / (K : ℝ)))
    fun m ↦ (hφc.comp ((continuous_const.add continuous_id).div_const _)).mul
      (hφc.comp ((continuous_const.add continuous_id).div_const _))]
  refine intervalIntegral.integral_congr fun z _ ↦ ?_
  have hcrt := sum_range_mul_mod_coprime J.pos K.pos hcop fun a b ↦
    φ (((a : ℝ) + z) / (J : ℝ)) * φ (((b : ℝ) + z) / (K : ℝ))
  simp only [M]; rw [hcrt, ← Finset.sum_mul_sum]

/-- Chinese-remainder-theorem factorization of $\langle \mathcal{C}_J, \mathcal{C}_K \rangle$ for
coprime $J, K \in \mathbb{N}^+$. -/
lemma inner_calCLp_coprime_factor {J K : ℕ+} (hcop : Nat.Coprime (J : ℕ) (K : ℕ)) :
    ⟪calCLp 2 J, calCLp 2 K⟫_ℝ =
      ((J : ℝ) * (K : ℝ))⁻¹ *
        ∫ z in (0 : ℝ)..1,
          (∑ a ∈ Finset.range (J : ℕ), calC (((a : ℝ) + z) / (J : ℝ))) *
            (∑ b ∈ Finset.range (K : ℕ), calC (((b : ℝ) + z) / (K : ℝ))) := by
  rw [inner_calCLp_eq_integral]; simp only [calCDilate_apply]
  exact crt_integral_factor continuous_calC calC_periodic hcop

private lemma integral_linear_sq (a b c d : ℝ) (hc : c ≠ 0) :
    ∫ z in a..b, (c * z + d) ^ 2 = ((c * b + d) ^ 3 - (c * a + d) ^ 3) / (3 * c) := by
  have hd : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun z : ℝ ↦ (c * z + d) ^ 3 / (3 * c)) ((c * x + d) ^ 2) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ c * z + d) c x := by
      simpa using ((hasDerivAt_id x).const_mul c).add_const d
    exact ((h1.pow 3).div_const (3 * c)).congr_deriv (by field_simp [hc]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((((continuous_const.mul continuous_id).add continuous_const).pow 2).intervalIntegrable _ _)]
  ring

/-- Unit-square norm $\int_0^1 \mathcal{C}(z)^2\,dz = 1 / 3$. -/
lemma integral_calC_sq : ∫ z in (0 : ℝ)..1, calC z ^ 2 = 1 / 3 := by
  have hcont : Continuous fun z : ℝ ↦ calC z ^ 2 := continuous_calC.pow 2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (b := (1 / 2 : ℝ)) (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hleft : ∫ z in (0 : ℝ)..(1 / 2), calC z ^ 2 = ∫ z in (0 : ℝ)..(1 / 2), (-4 * z + 1) ^ 2 :=
    intervalIntegral.integral_congr fun z hz ↦ by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hz
      rw [calC_of_lt_half hz.1 hz.2]; ring
  have hright : ∫ z in (1 / 2 : ℝ)..1, calC z ^ 2 = ∫ z in (1 / 2 : ℝ)..1, (4 * z + -3) ^ 2 :=
    intervalIntegral.integral_congr fun z hz ↦ by
      rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hz
      rw [calC_of_ge_half hz.1 hz.2]; ring
  rw [hleft, hright, integral_linear_sq 0 (1 / 2) (-4) 1 (by norm_num),
    integral_linear_sq (1 / 2) 1 4 (-3) (by norm_num)]; norm_num

private lemma inner_calCLp_coprime_of_even_or {J K : ℕ+} (hcop : Nat.Coprime (J : ℕ) (K : ℕ))
    (hev : Even (J : ℕ) ∨ Even (K : ℕ)) : ⟪calCLp 2 J, calCLp 2 K⟫_ℝ = 0 := by
  rw [inner_calCLp_coprime_factor hcop]; rcases hev with hJ | hK <;> simp [kubertSum_calC_even, *]

private lemma inner_calSLp_coprime_of_even_or {J K : ℕ+} (hcop : Nat.Coprime (J : ℕ) (K : ℕ))
    (hev : Even (J : ℕ) ∨ Even (K : ℕ)) : ⟪calSLp 2 J, calSLp 2 K⟫_ℝ = 0 := by
  rw [inner_calSLp_eq_integral]; simp only [calSDilate_apply]
  rw [crt_integral_factor continuous_calS calS_periodic hcop]
  rcases hev with hJ | hK <;> simp [kubertSum_calS_even, *]

private lemma inner_calCLp_coprime_odd {J K : ℕ+} (hcop : Nat.Coprime (J : ℕ) (K : ℕ))
    (hJ : Odd (J : ℕ)) (hK : Odd (K : ℕ)) :
    ⟪calCLp 2 J, calCLp 2 K⟫_ℝ = 1 / (3 * (J : ℝ) ^ 2 * (K : ℝ) ^ 2) := by
  rw [inner_calCLp_coprime_factor hcop]
  have hint : ∫ z in (0 : ℝ)..1,
      (∑ a ∈ Finset.range (J : ℕ), calC (((a : ℝ) + z) / (J : ℝ))) *
        (∑ b ∈ Finset.range (K : ℕ), calC (((b : ℝ) + z) / (K : ℝ))) =
      ∫ z in (0 : ℝ)..1, ((J : ℝ) * (K : ℝ))⁻¹ * calC z ^ 2 := by
    rw [intervalIntegral_eq_integral_unitIoo, intervalIntegral_eq_integral_unitIoo,
      unitIooMeasure_eq_Ico]
    exact setIntegral_congr_fun measurableSet_Ico fun z hz ↦ by
      rw [kubertSum_calC_odd hJ hz, kubertSum_calC_odd hK hz]; ring
  have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr J.ne_zero
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr K.ne_zero
  rw [hint, intervalIntegral.integral_const_mul, integral_calC_sq]; field_simp [hJ0, hK0]

/-- Mod-$4$ sign $\varepsilon_J \in \{-1, +1\}$: $+1$ if $J \equiv 1 \pmod 4$, else $-1$. -/
def oddModFourSign (J : ℕ) : ℝ := if J % 4 = 1 then 1 else -1
/-- Definitional expansion of `oddModFourSign`. -/
lemma oddModFourSign_def : oddModFourSign = fun J : ℕ ↦ if J % 4 = 1 then 1 else -1 := by rfl
/-- Pointwise evaluation of `oddModFourSign`. -/
@[grind =] lemma oddModFourSign_apply (J : ℕ) :
    oddModFourSign J = if J % 4 = 1 then 1 else -1 := by rfl
/-- `oddModFourSign J` squares to $1$. -/
@[simp] lemma oddModFourSign_sq (J : ℕ) : oddModFourSign J ^ 2 = 1 := by
  rw [oddModFourSign_apply]; split_ifs <;> norm_num
/-- `oddModFourSign J` is self-inverse under multiplication. -/
@[simp] lemma oddModFourSign_mul_self (J : ℕ) : oddModFourSign J * oddModFourSign J = 1 := by
  rw [oddModFourSign_apply]; split_ifs <;> norm_num
/-- `oddModFourSign J` has unit absolute value. -/
@[simp] lemma abs_oddModFourSign (J : ℕ) : |oddModFourSign J| = 1 := by
  rw [oddModFourSign_apply]; split_ifs <;> norm_num

/-- Quarter-period phase-shift identity $\mathcal{S}(Jx) = \varepsilon_J \mathcal{C}(J(x - 1/4))$
for odd $J \in \mathbb{N}$. -/
lemma calS_odd_mul {J : ℕ} (hJ : Odd J) (x : ℝ) :
    calS ((J : ℝ) * x) = oddModFourSign J * calC ((J : ℝ) * (x - 1 / 4)) := by
  rw [calS_eq_calC_sub_quarter, oddModFourSign_apply]
  set q : ℕ := J / 4
  rcases (by have := Nat.odd_iff.mp hJ; omega : J % 4 = 1 ∨ J % 4 = 3) with h1 | h3
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, one_mul]
    have hdiv : (J : ℝ) = 4 * (q : ℝ) + 1 := by exact_mod_cast (by omega : J = 4 * q + 1)
    rw [show (J : ℝ) * x - 1 / 4 = (J : ℝ) * (x - 1 / 4) + ((q : ℤ) : ℝ) by
      rw [hdiv, Int.cast_natCast]; ring, calC_periodic]
  · rw [ite_eq_right_iff.mpr fun h ↦ by omega, neg_one_mul]
    have hdiv : (J : ℝ) = 4 * (q : ℝ) + 3 := by exact_mod_cast (by omega : J = 4 * q + 3)
    rw [show (J : ℝ) * x - 1 / 4 = ((J : ℝ) * (x - 1 / 4) + 1 / 2) + ((q : ℤ) : ℝ) by
      rw [hdiv, Int.cast_natCast]; ring, calC_periodic, calC_add_half]

/-- Dyadic sign $\varepsilon_j = \varepsilon_{j / 2^{v_2(j)}} \in \{-1, +1\}$ for $j \in
\mathbb{N}^+$. -/
def dyadicOddSign (j : ℕ+) : ℝ := oddModFourSign ((j : ℕ) / 2 ^ padicValNat 2 (j : ℕ))
/-- Definitional expansion of `dyadicOddSign`. -/
lemma dyadicOddSign_def :
    dyadicOddSign = fun j : ℕ+ ↦ oddModFourSign ((j : ℕ) / 2 ^ padicValNat 2 (j : ℕ)) := by rfl
/-- Pointwise evaluation of `dyadicOddSign`. -/
@[grind =] lemma dyadicOddSign_apply (j : ℕ+) :
    dyadicOddSign j = oddModFourSign ((j : ℕ) / 2 ^ padicValNat 2 (j : ℕ)) := by rfl
/-- `dyadicOddSign j` squares to $1$. -/
@[simp] lemma dyadicOddSign_sq (j : ℕ+) : dyadicOddSign j ^ 2 = 1 := by
  rw [dyadicOddSign_apply]; exact oddModFourSign_sq _
/-- `dyadicOddSign j` is self-inverse under multiplication. -/
@[simp] lemma dyadicOddSign_mul_self (j : ℕ+) : dyadicOddSign j * dyadicOddSign j = 1 := by
  rw [dyadicOddSign_apply]; exact oddModFourSign_mul_self _
/-- `dyadicOddSign j` has unit absolute value. -/
@[simp] lemma abs_dyadicOddSign (j : ℕ+) : |dyadicOddSign j| = 1 := by
  rw [dyadicOddSign_apply]; exact abs_oddModFourSign _

private lemma mul_div_two_pow_padicValNat (n : ℕ) :
    2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) = n :=
  Nat.mul_div_cancel' (Nat.padicValNat_def ▸ pow_multiplicity_dvd 2 n)

private lemma odd_div_two_pow_padicValNat {n : ℕ} (hn : n ≠ 0) :
    Odd (n / 2 ^ padicValNat 2 n) := by
  rw [Nat.odd_iff]
  by_contra hnot
  obtain ⟨t, ht⟩ : 2 ∣ n / 2 ^ padicValNat 2 n := by omega
  have hdvd_succ : 2 ^ (padicValNat 2 n + 1) ∣ n := ⟨t, by
    calc n = 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) :=
          (mul_div_two_pow_padicValNat n).symm
      _ = 2 ^ (padicValNat 2 n + 1) * t := by rw [ht]; ring⟩
  exact pow_succ_multiplicity_not_dvd hn (Nat.padicValNat_def ▸ hdvd_succ)

private lemma padicValNat_two_eq_zero_iff_odd {n : ℕ} (hn : n ≠ 0) :
    padicValNat 2 n = 0 ↔ Odd n := by
  rw [Nat.padicValNat_def, Nat.multiplicity_eq_zero_iff]
  simp only [OfNat.ofNat_ne_one, hn, false_or, Nat.odd_iff, Nat.dvd_iff_mod_eq_zero]; omega

private lemma padicValNat_div_gcd_eq_iff (j k : ℕ+) :
    padicValNat 2 ((j : ℕ) / Nat.gcd (j : ℕ) (k : ℕ)) =
      padicValNat 2 ((k : ℕ) / Nat.gcd (j : ℕ) (k : ℕ)) ↔
      padicValNat 2 (j : ℕ) = padicValNat 2 (k : ℕ) := by
  set ℓ := Nat.gcd (j : ℕ) (k : ℕ)
  have hℓ : ℓ ≠ 0 := (Nat.gcd_pos_of_pos_left _ j.pos).ne'
  have hJ : (j : ℕ) / ℓ ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd j.pos (Nat.gcd_dvd_left _ _)) (Nat.pos_of_ne_zero hℓ)).ne'
  have hK : (k : ℕ) / ℓ ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd k.pos (Nat.gcd_dvd_right _ _)) (Nat.pos_of_ne_zero hℓ)).ne'
  have hj : padicValNat 2 (ℓ * ((j : ℕ) / ℓ)) =
      padicValNat 2 ℓ + padicValNat 2 ((j : ℕ) / ℓ) := by
    simp only [Nat.padicValNat_def]; exact Nat.multiplicity_mul hℓ hJ
  have hk : padicValNat 2 (ℓ * ((k : ℕ) / ℓ)) =
      padicValNat 2 ℓ + padicValNat 2 ((k : ℕ) / ℓ) := by
    simp only [Nat.padicValNat_def]; exact Nat.multiplicity_mul hℓ hK
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at hj
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)] at hk
  omega

/-- Vanishing of $\langle \mathcal{C}_j, \mathcal{C}_k \rangle$ and
$\langle \mathcal{S}_j, \mathcal{S}_k \rangle$ when $v_2(j) \ne v_2(k)$. -/
lemma lem21_diff_two_pow (j k : ℕ+) (h : padicValNat 2 (j : ℕ) ≠ padicValNat 2 (k : ℕ)) :
    ⟪calCLp 2 j, calCLp 2 k⟫_ℝ = 0 ∧ ⟪calSLp 2 j, calSLp 2 k⟫_ℝ = 0 := by
  have hℓ : 0 < Nat.gcd (j : ℕ) (k : ℕ) := Nat.gcd_pos_of_pos_left _ j.pos
  set J : ℕ+ := ⟨(j : ℕ) / Nat.gcd (j : ℕ) (k : ℕ),
    Nat.div_pos (Nat.le_of_dvd j.pos (Nat.gcd_dvd_left _ _)) hℓ⟩
  set K : ℕ+ := ⟨(k : ℕ) / Nat.gcd (j : ℕ) (k : ℕ),
    Nat.div_pos (Nat.le_of_dvd k.pos (Nat.gcd_dvd_right _ _)) hℓ⟩
  have hcop : Nat.Coprime (J : ℕ) (K : ℕ) := Nat.coprime_div_gcd_div_gcd hℓ
  have hev : Even (J : ℕ) ∨ Even (K : ℕ) := by
    by_contra hno; push Not at hno
    exact mt (padicValNat_div_gcd_eq_iff j k).mp h
      (((padicValNat_two_eq_zero_iff_odd J.ne_zero).mpr hno.1).trans
        ((padicValNat_two_eq_zero_iff_odd K.ne_zero).mpr hno.2).symm)
  rw [inner_calCLp_div_gcd, inner_calSLp_div_gcd]
  exact ⟨inner_calCLp_coprime_of_even_or hcop hev, inner_calSLp_coprime_of_even_or hcop hev⟩

/-- Exact sign law $\langle \mathcal{S}_j, \mathcal{S}_k \rangle = \varepsilon_j \varepsilon_k
\langle \mathcal{C}_j, \mathcal{C}_k \rangle$ for all $j, k \in \mathbb{N}^+$. -/
lemma inner_calSLp_eq_dyadicOddSign_mul (j k : ℕ+) :
    ⟪calSLp 2 j, calSLp 2 k⟫_ℝ =
      dyadicOddSign j * dyadicOddSign k * ⟪calCLp 2 j, calCLp 2 k⟫_ℝ := by
  by_cases h : padicValNat 2 (j : ℕ) = padicValNat 2 (k : ℕ)
  · set r := padicValNat 2 (j : ℕ)
    set u := (j : ℕ) / 2 ^ r; set v := (k : ℕ) / 2 ^ r
    have hu_odd : Odd u := odd_div_two_pow_padicValNat j.ne_zero
    have hv_odd : Odd v := by simpa [v, r, h] using odd_div_two_pow_padicValNat k.ne_zero
    let U : ℕ+ := ⟨u, Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hu_odd⟩
    let V : ℕ+ := ⟨v, Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hv_odd⟩
    have hj_eq : (j : ℕ) = 2 ^ r * (U : ℕ) := (mul_div_two_pow_padicValNat (j : ℕ)).symm
    have hk_eq : (k : ℕ) = 2 ^ r * (V : ℕ) := by
      simpa [r, h, v, V] using (mul_div_two_pow_padicValNat (k : ℕ)).symm
    have h2r_pos : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
    rw [inner_calSLp_eq_integral, inner_calCLp_eq_integral]
    simp only [calSDilate_apply, calCDilate_apply]
    rw [integral_dilate_mul_left continuous_calS calS_periodic h2r_pos hj_eq hk_eq,
      integral_dilate_mul_left continuous_calC calC_periodic h2r_pos hj_eq hk_eq,
      dyadicOddSign_apply, dyadicOddSign_apply, ← h]
    change (∫ y in (0 : ℝ)..1, calS ((u : ℝ) * y) * calS ((v : ℝ) * y)) =
      oddModFourSign u * oddModFourSign v *
        (∫ y in (0 : ℝ)..1, calC ((u : ℝ) * y) * calC ((v : ℝ) * y))
    rw [show (fun y : ℝ ↦ calS ((u : ℝ) * y) * calS ((v : ℝ) * y)) =
        fun y : ℝ ↦ oddModFourSign u * oddModFourSign v *
          (calC ((u : ℝ) * (y - 1 / 4)) * calC ((v : ℝ) * (y - 1 / 4))) by
      ext y; rw [calS_odd_mul hu_odd y, calS_odd_mul hv_odd y]; ring,
      intervalIntegral.integral_const_mul]
    congr 1
    let ψ : ℝ → ℝ := fun y ↦ calC ((u : ℝ) * y) * calC ((v : ℝ) * y)
    have hperψ : Function.Periodic ψ 1 := fun y ↦ by
      simp only [ψ]
      rw [show (u : ℝ) * (y + 1) = (u : ℝ) * y + ((u : ℤ) : ℝ) by push_cast; ring,
        show (v : ℝ) * (y + 1) = (v : ℝ) * y + ((v : ℤ) : ℝ) by push_cast; ring,
        calC_periodic, calC_periodic]
    change ∫ y in (0 : ℝ)..1, ψ (y - 1 / 4) = ∫ y in (0 : ℝ)..1, ψ y
    rw [intervalIntegral.integral_comp_sub_right ψ (1 / 4 : ℝ) (a := (0 : ℝ)) (b := 1)]
    convert hperψ.intervalIntegral_add_eq (-1 / 4 : ℝ) 0 using 2 <;> ring
  · obtain ⟨hC, hS⟩ := lem21_diff_two_pow j k h; simp [hC, hS]

/-- Orthogonality $\langle \mathcal{C}_j, \mathcal{S}_k \rangle_{L^2(0,1)} = 0$. -/
lemma lem21_calC_calS_orthog (j k : ℕ+) : ⟪calCLp 2 j, calSLp 2 k⟫_ℝ = 0 :=
  lem21_inner_calC_calS j k

/-- Closed-form formula $3\langle \mathcal{C}_j, \mathcal{C}_k \rangle = \gcd(j, k)^4 / (j^2 k^2)$
when $v_2(j) = v_2(k)$. -/
lemma lem21_same_two_pow_calC (j k : ℕ+) (h : padicValNat 2 (j : ℕ) = padicValNat 2 (k : ℕ)) :
    3 * ⟪calCLp 2 j, calCLp 2 k⟫_ℝ =
      (Nat.gcd (j : ℕ) (k : ℕ) : ℝ) ^ 4 / ((j : ℝ) ^ 2 * (k : ℝ) ^ 2) := by
  set ℓ := Nat.gcd (j : ℕ) (k : ℕ); have hℓ : 0 < ℓ := Nat.gcd_pos_of_pos_left _ j.pos
  set J : ℕ+ := ⟨(j : ℕ) / ℓ, Nat.div_pos (Nat.le_of_dvd j.pos (Nat.gcd_dvd_left _ _)) hℓ⟩
  set K : ℕ+ := ⟨(k : ℕ) / ℓ, Nat.div_pos (Nat.le_of_dvd k.pos (Nat.gcd_dvd_right _ _)) hℓ⟩
  have hcop : Nat.Coprime (J : ℕ) (K : ℕ) := Nat.coprime_div_gcd_div_gcd hℓ
  have hJK_eq : padicValNat 2 (J : ℕ) = padicValNat 2 (K : ℕ) :=
    (padicValNat_div_gcd_eq_iff j k).mpr h
  have hJ_odd : Odd (J : ℕ) := by
    rw [← padicValNat_two_eq_zero_iff_odd J.ne_zero]; by_contra hne0
    have hdvd1 : 2 ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd
      (Nat.multiplicity_dvd_of_ne_zero (Nat.padicValNat_def ▸ hne0))
      (Nat.multiplicity_dvd_of_ne_zero (Nat.padicValNat_def ▸ hJK_eq ▸ hne0))
    omega
  have hK_odd : Odd (K : ℕ) := (padicValNat_two_eq_zero_iff_odd K.ne_zero).mp
    (hJK_eq.symm.trans ((padicValNat_two_eq_zero_iff_odd J.ne_zero).mpr hJ_odd))
  rw [inner_calCLp_div_gcd, inner_calCLp_coprime_odd hcop hJ_odd hK_odd]
  have hj_r : (j : ℝ) = (ℓ : ℝ) * (J : ℝ) :=
    by exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left (j : ℕ) (k : ℕ))).symm
  have hk_r : (k : ℝ) = (ℓ : ℝ) * (K : ℝ) :=
    by exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right (j : ℕ) (k : ℕ))).symm
  have hℓ0 : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
  have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr J.ne_zero
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr K.ne_zero
  rw [hj_r, hk_r]; field_simp [hℓ0, hJ0, hK0]

private lemma inner_calCLp_pos_of_same_two_pow {j k : ℕ+}
    (h : padicValNat 2 (j : ℕ) = padicValNat 2 (k : ℕ)) : 0 < ⟪calCLp 2 j, calCLp 2 k⟫_ℝ := by
  have h3 := lem21_same_two_pow_calC j k h
  have hg_pos : (0 : ℝ) < (Nat.gcd (j : ℕ) (k : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left _ j.pos)
  have hrhs : 0 < (Nat.gcd (j : ℕ) (k : ℕ) : ℝ) ^ 4 / ((j : ℝ) ^ 2 * (k : ℝ) ^ 2) :=
    div_pos (by positivity) (mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr j.pos))
      (sq_pos_of_pos (Nat.cast_pos.mpr k.pos)))
  linarith

/-- Closed-form magnitude formula $3|\langle \mathcal{S}_j, \mathcal{S}_k \rangle| =
\gcd(j, k)^4 / (j^2 k^2)$ when $v_2(j) = v_2(k)$. -/
lemma lem21_same_two_pow_abs_calS (j k : ℕ+)
    (h : padicValNat 2 (j : ℕ) = padicValNat 2 (k : ℕ)) :
    3 * |⟪calSLp 2 j, calSLp 2 k⟫_ℝ| =
      (Nat.gcd (j : ℕ) (k : ℕ) : ℝ) ^ 4 / ((j : ℝ) ^ 2 * (k : ℝ) ^ 2) := by
  rw [inner_calSLp_eq_dyadicOddSign_mul, abs_mul, abs_mul, abs_dyadicOddSign, abs_dyadicOddSign,
    one_mul, one_mul, abs_of_nonneg (inner_calCLp_pos_of_same_two_pow h).le]
  exact lem21_same_two_pow_calC j k h

/-- Necessary and sufficient parity criterion for negativity of
$\langle \mathcal{S}_j, \mathcal{S}_k \rangle$ when $v_2(j) = v_2(k)$. -/
lemma lem21_same_two_pow_calS_neg_iff (j k : ℕ+)
    (h : padicValNat 2 (j : ℕ) = padicValNat 2 (k : ℕ)) :
    ⟪calSLp 2 j, calSLp 2 k⟫_ℝ < 0 ↔
      Even (((j : ℕ) + (k : ℕ)) / (2 * Nat.gcd (j : ℕ) (k : ℕ))) := by
  have hC_pos := inner_calCLp_pos_of_same_two_pow h
  have hmul_neg : ⟪calSLp 2 j, calSLp 2 k⟫_ℝ < 0 ↔ dyadicOddSign j * dyadicOddSign k < 0 := by
    rw [inner_calSLp_eq_dyadicOddSign_mul]; constructor <;> intro hlt <;> nlinarith
  set r := padicValNat 2 (j : ℕ); set u := (j : ℕ) / 2 ^ r; set v := (k : ℕ) / 2 ^ r
  have hu_odd : Odd u := odd_div_two_pow_padicValNat j.ne_zero
  have hv_odd : Odd v := by simpa [v, r, h] using odd_div_two_pow_padicValNat k.ne_zero
  have hj_eq : (j : ℕ) = 2 ^ r * u := (mul_div_two_pow_padicValNat (j : ℕ)).symm
  have hk_eq : (k : ℕ) = 2 ^ r * v := by
    simpa [r, h, v] using (mul_div_two_pow_padicValNat (k : ℕ)).symm
  rw [hmul_neg, dyadicOddSign_apply, dyadicOddSign_apply, ← h]
  change oddModFourSign u * oddModFourSign v < 0 ↔
    Even (((j : ℕ) + (k : ℕ)) / (2 * Nat.gcd (j : ℕ) (k : ℕ)))
  have hsign_iff : oddModFourSign u * oddModFourSign v < 0 ↔ 4 ∣ u + v := by
    rw [oddModFourSign_apply, oddModFourSign_apply, Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
    rcases (by have := Nat.odd_iff.mp hu_odd; omega : u % 4 = 1 ∨ u % 4 = 3) with hu | hu <;>
      rcases (by have := Nat.odd_iff.mp hv_odd; omega : v % 4 = 1 ∨ v % 4 = 3) with hv | hv <;>
      simp [hu, hv]
  set d := Nat.gcd u v; set J' := u / d; set K' := v / d
  have hd_pos : 0 < d :=
    Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hu_odd)
  have hu_d : u = d * J' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left u v)).symm
  have hv_d : v = d * K' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)).symm
  obtain ⟨hd_odd, hJ'_odd⟩ := Nat.odd_mul.mp (hu_d ▸ hu_odd)
  have hK'_odd : Odd K' := (Nat.odd_mul.mp (hv_d ▸ hv_odd)).2
  have hquot : ((j : ℕ) + (k : ℕ)) / (2 * Nat.gcd (j : ℕ) (k : ℕ)) = (J' + K') / 2 := by
    rw [show (j : ℕ) + (k : ℕ) = (2 ^ r * d) * (J' + K') by rw [hj_eq, hk_eq, hu_d, hv_d]; ring,
      show 2 * Nat.gcd (j : ℕ) (k : ℕ) = (2 ^ r * d) * 2 by
        rw [hj_eq, hk_eq, Nat.gcd_mul_left]; ring,
      Nat.mul_div_mul_left _ _ (Nat.mul_pos (by positivity) hd_pos)]
  have hcop4 : Nat.Coprime 4 d := (Nat.prime_two.coprime_iff_not_dvd.mpr fun hdvd ↦ by
    have := Nat.odd_iff.mp hd_odd; omega).pow_left 2
  rw [hsign_iff, hquot, show (4 ∣ u + v) ↔ 4 ∣ J' + K' from by
    rw [show u + v = d * (J' + K') by rw [hu_d, hv_d]; ring]
    exact ⟨fun h4 ↦ hcop4.dvd_of_dvd_mul_left h4, fun h4 ↦ dvd_mul_of_dvd_right h4 d⟩,
    Nat.even_iff]
  have := Nat.odd_iff.mp hJ'_odd; have := Nat.odd_iff.mp hK'_odd; omega

/-- Complete closed-form evaluation of the $L^2(0, 1)$ inner products among $\mathcal{C}_j$ and
$\mathcal{S}_k$. -/
theorem lem21 (j k : ℕ+) :
    ⟪calCLp 2 j, calSLp 2 k⟫_ℝ = 0 ∧
      (padicValNat 2 (j : ℕ) ≠ padicValNat 2 (k : ℕ) →
        ⟪calCLp 2 j, calCLp 2 k⟫_ℝ = 0 ∧ ⟪calSLp 2 j, calSLp 2 k⟫_ℝ = 0) ∧
      (padicValNat 2 (j : ℕ) = padicValNat 2 (k : ℕ) →
        3 * ⟪calCLp 2 j, calCLp 2 k⟫_ℝ =
          (Nat.gcd (j : ℕ) (k : ℕ) : ℝ) ^ 4 / ((j : ℝ) ^ 2 * (k : ℝ) ^ 2) ∧
        3 * |⟪calSLp 2 j, calSLp 2 k⟫_ℝ| =
          (Nat.gcd (j : ℕ) (k : ℕ) : ℝ) ^ 4 / ((j : ℝ) ^ 2 * (k : ℝ) ^ 2)) ∧
      (padicValNat 2 (j : ℕ) = padicValNat 2 (k : ℕ) →
        (⟪calSLp 2 j, calSLp 2 k⟫_ℝ < 0 ↔
          Even (((j : ℕ) + (k : ℕ)) / (2 * Nat.gcd (j : ℕ) (k : ℕ))))) :=
  ⟨lem21_calC_calS_orthog j k, lem21_diff_two_pow j k,
    fun h ↦ ⟨lem21_same_two_pow_calC j k h, lem21_same_two_pow_abs_calS j k h⟩,
    lem21_same_two_pow_calS_neg_iff j k⟩

end CRTInnerProducts

/-! ### 3. Truncated Gram Matrices and Isospectrality -/

section GramSpectra

/-- Truncated $N \times N$ Gram matrix $G_N^{\mathcal{C}} =
(\langle \mathcal{C}_j, \mathcal{C}_k \rangle)_{j,k=1}^N$. -/
def gramC (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun a b ↦ ⟪calCLp 2 a.val.succPNat, calCLp 2 b.val.succPNat⟫_ℝ
lemma gramC_def (N : ℕ) : gramC N = Matrix.of fun a b : Fin N ↦
    ⟪calCLp 2 a.val.succPNat, calCLp 2 b.val.succPNat⟫_ℝ := by rfl
@[simp, grind =] lemma gramC_apply (N : ℕ) (a b : Fin N) :
    gramC N a b = ⟪calCLp 2 a.val.succPNat, calCLp 2 b.val.succPNat⟫_ℝ := by rfl

/-- Truncated $N \times N$ Gram matrix $G_N^{\mathcal{S}} =
(\langle \mathcal{S}_j, \mathcal{S}_k \rangle)_{j,k=1}^N$. -/
def gramS (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun a b ↦ ⟪calSLp 2 a.val.succPNat, calSLp 2 b.val.succPNat⟫_ℝ
lemma gramS_def (N : ℕ) : gramS N = Matrix.of fun a b : Fin N ↦
    ⟪calSLp 2 a.val.succPNat, calSLp 2 b.val.succPNat⟫_ℝ := by rfl
@[simp, grind =] lemma gramS_apply (N : ℕ) (a b : Fin N) :
    gramS N a b = ⟪calSLp 2 a.val.succPNat, calSLp 2 b.val.succPNat⟫_ℝ := by rfl

/-- Dyadic index subset $I_N^r = \{a \in \mathrm{Fin}\,N : v_2(a + 1) = r\}$. -/
def dyadicIndexSet (N r : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun a : Fin N ↦ padicValNat 2 (a.val + 1) = r
lemma dyadicIndexSet_def (N r : ℕ) : dyadicIndexSet N r =
    Finset.univ.filter fun a : Fin N ↦ padicValNat 2 (a.val + 1) = r := by rfl
@[simp, grind =] lemma mem_dyadicIndexSet {N r : ℕ} {a : Fin N} :
    a ∈ dyadicIndexSet N r ↔ padicValNat 2 (a.val + 1) = r := by simp [dyadicIndexSet_def]

/-- Exact divisibility characterization $a \in I_N^r \iff 2^r \mid (a + 1) \land 2^{r+1} \nmid
(a + 1)$. -/
lemma mem_dyadicIndexSet_iff_dvd {N r : ℕ} {a : Fin N} :
    a ∈ dyadicIndexSet N r ↔ 2 ^ r ∣ a.val + 1 ∧ ¬2 ^ (r + 1) ∣ a.val + 1 := by
  rw [mem_dyadicIndexSet, Nat.padicValNat_def]
  have hne : a.val + 1 ≠ 0 := Nat.succ_ne_zero _
  rw [Nat.pow_dvd_iff_le_multiplicity (by decide) hne,
    Nat.pow_dvd_iff_le_multiplicity (by decide) hne]; omega

/-- Principal dyadic block $G_{N, r}^{\mathcal{C}}$ restricted to $I_N^r$. -/
def gramBlockC (N r : ℕ) : Matrix (dyadicIndexSet N r) (dyadicIndexSet N r) ℝ :=
  Matrix.of fun a b ↦ ⟪calCLp 2 a.1.val.succPNat, calCLp 2 b.1.val.succPNat⟫_ℝ
lemma gramBlockC_def (N r : ℕ) : gramBlockC N r = Matrix.of fun a b : dyadicIndexSet N r ↦
    ⟪calCLp 2 a.1.val.succPNat, calCLp 2 b.1.val.succPNat⟫_ℝ := by rfl
@[simp, grind =] lemma gramBlockC_apply (N r : ℕ) (a b : dyadicIndexSet N r) :
    gramBlockC N r a b = ⟪calCLp 2 a.1.val.succPNat, calCLp 2 b.1.val.succPNat⟫_ℝ := by rfl

/-- Principal dyadic block $G_{N, r}^{\mathcal{S}}$ restricted to $I_N^r$. -/
def gramBlockS (N r : ℕ) : Matrix (dyadicIndexSet N r) (dyadicIndexSet N r) ℝ :=
  Matrix.of fun a b ↦ ⟪calSLp 2 a.1.val.succPNat, calSLp 2 b.1.val.succPNat⟫_ℝ
lemma gramBlockS_def (N r : ℕ) : gramBlockS N r = Matrix.of fun a b : dyadicIndexSet N r ↦
    ⟪calSLp 2 a.1.val.succPNat, calSLp 2 b.1.val.succPNat⟫_ℝ := by rfl
@[simp, grind =] lemma gramBlockS_apply (N r : ℕ) (a b : dyadicIndexSet N r) :
    gramBlockS N r a b = ⟪calSLp 2 a.1.val.succPNat, calSLp 2 b.1.val.succPNat⟫_ℝ := by rfl

/-- Diagonal sign matrix $D_{N, r}$ on the dyadic block $I_N^r$. -/
def diagSignBlock (N r : ℕ) : Matrix (dyadicIndexSet N r) (dyadicIndexSet N r) ℝ :=
  Matrix.diagonal fun a ↦ dyadicOddSign a.1.val.succPNat
lemma diagSignBlock_def (N r : ℕ) : diagSignBlock N r =
    Matrix.diagonal fun a : dyadicIndexSet N r ↦ dyadicOddSign a.1.val.succPNat := by rfl
@[simp] lemma diagSignBlock_apply_same (N r : ℕ) (a : dyadicIndexSet N r) :
    diagSignBlock N r a a = dyadicOddSign a.1.val.succPNat := by simp [diagSignBlock_def]
lemma diagSignBlock_apply_ne (N r : ℕ) {a b : dyadicIndexSet N r} (h : a ≠ b) :
    diagSignBlock N r a b = 0 := Matrix.diagonal_apply_ne _ h
@[simp] lemma diagSignBlock_mul_self (N r : ℕ) :
    diagSignBlock N r * diagSignBlock N r = 1 := by
  rw [diagSignBlock_def, Matrix.diagonal_mul_diagonal]; simp

/-- Full $N \times N$ diagonal sign matrix $D_N = \mathrm{diag}(\varepsilon_1, \dots,
\varepsilon_N)$. -/
def diagSign (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun a ↦ dyadicOddSign a.val.succPNat
lemma diagSign_def (N : ℕ) :
    diagSign N = Matrix.diagonal fun a : Fin N ↦ dyadicOddSign a.val.succPNat := by rfl
@[simp] lemma diagSign_apply_same (N : ℕ) (a : Fin N) :
    diagSign N a a = dyadicOddSign a.val.succPNat := by simp [diagSign_def]
lemma diagSign_apply_ne (N : ℕ) {a b : Fin N} (h : a ≠ b) : diagSign N a b = 0 :=
  Matrix.diagonal_apply_ne _ h
@[simp] lemma diagSign_mul_self (N : ℕ) : diagSign N * diagSign N = 1 := by
  rw [diagSign_def, Matrix.diagonal_mul_diagonal]; simp

/-- Symmetry of $G_N^{\mathcal{C}}$. -/
lemma gramC_isSymm (N : ℕ) : (gramC N).IsSymm := by ext a b; simp [real_inner_comm]
/-- Symmetry of $G_N^{\mathcal{S}}$. -/
lemma gramS_isSymm (N : ℕ) : (gramS N).IsSymm := by ext a b; simp [real_inner_comm]
/-- Hermitian property of $G_N^{\mathcal{C}}$ over $\mathbb{R}$. -/
lemma gramC_isHermitian (N : ℕ) : (gramC N).IsHermitian := by
  rw [Matrix.IsHermitian.ext_iff]; intro a b; simp [real_inner_comm]
/-- Hermitian property of $G_N^{\mathcal{S}}$ over $\mathbb{R}$. -/
lemma gramS_isHermitian (N : ℕ) : (gramS N).IsHermitian := by
  rw [Matrix.IsHermitian.ext_iff]; intro a b; simp [real_inner_comm]

/-- Off-block vanishing of $G_N^{\mathcal{C}}$ across distinct dyadic levels. -/
lemma gramC_off_block_zero {N : ℕ} (a b : Fin N)
    (h : padicValNat 2 (a.val + 1) ≠ padicValNat 2 (b.val + 1)) : gramC N a b = 0 := by
  rw [gramC_apply]; exact (lem21_diff_two_pow a.val.succPNat b.val.succPNat (by simpa using h)).1

/-- Off-block vanishing of $G_N^{\mathcal{S}}$ across distinct dyadic levels. -/
lemma gramS_off_block_zero {N : ℕ} (a b : Fin N)
    (h : padicValNat 2 (a.val + 1) ≠ padicValNat 2 (b.val + 1)) : gramS N a b = 0 := by
  rw [gramS_apply]; exact (lem21_diff_two_pow a.val.succPNat b.val.succPNat (by simpa using h)).2

/-- Conjugation identity $G_{N, r}^{\mathcal{S}} = D_{N, r} G_{N, r}^{\mathcal{C}} D_{N, r}$. -/
lemma gramBlockS_eq_conj_gramBlockC (N r : ℕ) :
    gramBlockS N r = diagSignBlock N r * gramBlockC N r * diagSignBlock N r := by
  ext a b; rw [diagSignBlock_def, Matrix.mul_diagonal, Matrix.diagonal_mul, gramBlockS_apply,
    gramBlockC_apply, inner_calSLp_eq_dyadicOddSign_mul]; ring

/-- Global diagonal sign conjugation $G_N^{\mathcal{S}} = D_N G_N^{\mathcal{C}} D_N$. -/
lemma gramS_eq_conj_gramC (N : ℕ) : gramS N = diagSign N * gramC N * diagSign N := by
  ext a b; rw [diagSign_def, Matrix.mul_diagonal, Matrix.diagonal_mul, gramS_apply, gramC_apply,
    inner_calSLp_eq_dyadicOddSign_mul]; ring

private def conjAlgEquivOfMulSelfEqOne (R : Type*) {A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] (D : A) (hD : D * D = 1) : A ≃ₐ[R] A where
  toFun x := D * x * D
  invFun x := D * x * D
  left_inv x := by
    calc D * (D * x * D) * D = (D * D) * x * (D * D) := by simp only [mul_assoc]
      _ = x := by rw [hD, one_mul, mul_one]
  right_inv x := by
    calc D * (D * x * D) * D = (D * D) * x * (D * D) := by simp only [mul_assoc]
      _ = x := by rw [hD, one_mul, mul_one]
  map_mul' x y := by
    calc D * (x * y) * D = D * x * 1 * y * D := by simp only [mul_assoc, mul_one]
      _ = D * x * (D * D) * y * D := by rw [hD]
      _ = (D * x * D) * (D * y * D) := by simp only [mul_assoc]
  map_add' x y := by simp [mul_add, add_mul]
  commutes' r := by rw [← Algebra.commutes r D, mul_assoc, hD, mul_one]

/-- Equality of characteristic polynomials of $G_{N, r}^{\mathcal{C}}$ and
$G_{N, r}^{\mathcal{S}}$. -/
theorem charpoly_gramBlockC_eq_charpoly_gramBlockS (N r : ℕ) :
    (gramBlockC N r).charpoly = (gramBlockS N r).charpoly := by
  rw [gramBlockS_eq_conj_gramBlockC, Matrix.charpoly_mul_comm, ← mul_assoc,
    diagSignBlock_mul_self, one_mul]

/-- Equality of $\mathbb{R}$-spectra of $G_{N, r}^{\mathcal{C}}$ and $G_{N, r}^{\mathcal{S}}$. -/
theorem spectrum_gramBlockC_eq_spectrum_gramBlockS (N r : ℕ) :
    spectrum ℝ (gramBlockC N r) = spectrum ℝ (gramBlockS N r) := by
  rw [gramBlockS_eq_conj_gramBlockC]
  exact (AlgEquiv.spectrum_eq
    (conjAlgEquivOfMulSelfEqOne ℝ (diagSignBlock N r) (diagSignBlock_mul_self N r))
    (gramBlockC N r)).symm

/-- Equality of characteristic polynomials of $G_N^{\mathcal{C}}$ and $G_N^{\mathcal{S}}$. -/
theorem charpoly_gramC_eq_charpoly_gramS (N : ℕ) :
    (gramC N).charpoly = (gramS N).charpoly := by
  rw [gramS_eq_conj_gramC, Matrix.charpoly_mul_comm, ← mul_assoc, diagSign_mul_self, one_mul]

/-- Equality of the sorted eigenvalue tuples of $G_N^{\mathcal{C}}$ and $G_N^{\mathcal{S}}$. -/
theorem eigenvalues_gramC_eq_eigenvalues_gramS (N : ℕ) :
    (gramC_isHermitian N).eigenvalues = (gramS_isHermitian N).eigenvalues :=
  ((gramC_isHermitian N).eigenvalues_eq_eigenvalues_iff (gramS_isHermitian N)).mpr
    (charpoly_gramC_eq_charpoly_gramS N)

/-- Equality of $\mathbb{R}$-spectra of $G_N^{\mathcal{C}}$ and $G_N^{\mathcal{S}}$. -/
theorem spectrum_gramC_eq_spectrum_gramS_all (N : ℕ) :
    spectrum ℝ (gramC N) = spectrum ℝ (gramS N) := by
  rw [gramS_eq_conj_gramC]
  exact (AlgEquiv.spectrum_eq
    (conjAlgEquivOfMulSelfEqOne ℝ (diagSign N) (diagSign_mul_self N)) (gramC N)).symm

/-- For $N \ge 1$, the $\mathbb{R}$-spectrum of $G_N^{\mathcal{C}}$ is nonempty. -/
theorem spectrum_gramC_nonempty {N : ℕ} (hN : 1 ≤ N) : (spectrum ℝ (gramC N)).Nonempty :=
  ⟨(gramC_isHermitian N).eigenvalues ⟨0, hN⟩,
    (gramC_isHermitian N).eigenvalues_mem_spectrum_real ⟨0, hN⟩⟩

/-- For $N \ge 1$, the spectra of $G_N^{\mathcal{C}}$ and $G_N^{\mathcal{S}}$ coincide. -/
theorem spectrum_gramC_eq_spectrum_gramS {N : ℕ} (hN : 1 ≤ N) :
    spectrum ℝ (gramC N) = spectrum ℝ (gramS N) := by
  rcases N with _ | m; · omega
  exact spectrum_gramC_eq_spectrum_gramS_all (m + 1)

/-- Equality of complexified $\mathbb{C}$-spectra of $G_N^{\mathcal{C}}$ and
$G_N^{\mathcal{S}}$. -/
theorem spectrum_complex_gramC_eq_spectrum_complex_gramS (N : ℕ) :
    spectrum ℂ ((gramC N).map Complex.ofReal) = spectrum ℂ ((gramS N).map Complex.ofReal) := by
  let φ : Matrix (Fin N) (Fin N) ℝ →+* Matrix (Fin N) (Fin N) ℂ :=
    RingHom.mapMatrix Complex.ofRealHom
  have hD : φ (diagSign N) * φ (diagSign N) = 1 := by rw [← map_mul, diagSign_mul_self, map_one]
  change spectrum ℂ (φ (gramC N)) = spectrum ℂ (φ (gramS N))
  rw [show φ (gramS N) = φ (diagSign N) * φ (gramC N) * φ (diagSign N) by
    rw [gramS_eq_conj_gramC, map_mul, map_mul]]
  exact (AlgEquiv.spectrum_eq
    (conjAlgEquivOfMulSelfEqOne ℂ (φ (diagSign N)) hD) (φ (gramC N))).symm

end GramSpectra
end
end Papers.arxiv_2511_23179
end
