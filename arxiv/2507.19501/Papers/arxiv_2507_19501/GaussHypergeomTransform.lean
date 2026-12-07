module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Dwivedi, Juan Carlos Cortés, "On the
   dual valued generalized hypergeometric function and its special cases", arXiv:2507.19501
   (v1), https://arxiv.org/abs/2507.19501. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19501.GaussHypergeomIntegral

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Pfaff and Euler Transformations for `{}_2F_1` and Formalization-Note Counterexamples

Formalization of Theorem 7.2 (Eq. (7.31) Pfaff transformation and Eq. (7.32) Euler
transformation, TeX L680–726) of Dwivedi and Cortés, *On the dual valued generalized hypergeometric
function and its special cases* (`arXiv:2507.19501v1`), together with compiling counterexamples
for all five items in `README.md#formalization-notes`.

## Main declarations

* `Papers.«arxiv-2507.19501».dualGauss_euler_transform`: Theorem 7.2 Euler transformation
  (Eq. (7.32), TeX L686).
* `Papers.«arxiv-2507.19501».dualGauss_pfaff_transform`: Theorem 7.2 Pfaff transformation
  (Eq. (7.31), TeX L683).
* `Papers.«arxiv-2507.19501».erratum_unit_circle_threshold_counterexample`,
  `Papers.«arxiv-2507.19501».erratum_contig_U_power_counterexample`,
  `Papers.«arxiv-2507.19501».erratum_euler_Ioi_exponent_counterexample`,
  `Papers.«arxiv-2507.19501».erratum_confluent_third_integral_counterexample`,
  `Papers.«arxiv-2507.19501».erratum_gauss_unit_circle_threshold_counterexample`: counterexample
  witnesses for `README.md#formalization-notes`.

## Source correspondence

* Section 7 (`Special cases`, `arXiv:2507.19501v1`, TeX L680–726): Theorem 7.2 (Pfaff and Euler
  transformations).
-/

public section

namespace Papers.arxiv_2507_19501

open Real TrivSqZeroExt Filter MeasureTheory Polynomial
open scoped DualNumber Nat Topology BigOperators

/-! ### 6. Theorem 7.2: Pfaff and Euler Transformations (Eqs. (7.31) and (7.32)) -/

private def pfaffSigmaEquiv : (Σ k : ℕ, Fin (k + 1)) ≃ ℕ × ℕ where
  toFun s := (s.2.val, s.1 - s.2.val)
  invFun p := ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 p.2)⟩⟩
  left_inv := fun ⟨k, ⟨i, hi⟩⟩ ↦ by
    have hik : i ≤ k := Nat.lt_succ_iff.mp hi
    exact Sigma.ext (Nat.add_sub_of_le hik)
      ((Fin.heq_ext_iff (congrArg (· + 1) (Nat.add_sub_of_le hik))).mpr rfl)
  right_inv := fun ⟨m, n⟩ ↦ by simp

private lemma summable_pfaff_double (a b c u : ℝ) (hc : ∀ m : ℕ, c + m ≠ 0) (hu : |u| < 1 / 2) :
    Summable (fun p : ℕ × ℕ ↦
      ((ascPochhammer ℝ (p.1 + p.2)).eval a * (ascPochhammer ℝ p.1).eval (c - b) /
        ((ascPochhammer ℝ p.1).eval c * (p.1 ! : ℝ) * (p.2 ! : ℝ))) *
        (-1 : ℝ) ^ p.1 * u ^ (p.1 + p.2)) := by
  let N_a : ℕ := Nat.ceil (|a| + 1)
  have hNa1 : 1 ≤ N_a := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  obtain ⟨C_cb, _, hCcb⟩ := abs_ascPochhammer_le_factorial_mul_rpow (c - b)
  obtain ⟨c_c, hcc_pos, hcc⟩ :=
    factorial_mul_rpow_le_abs_ascPochhammer (c := c) (fun m h ↦ hc m (by linarith))
  let E : ℝ := max (|c - b| - c) 0
  let C_tot : ℝ := (max C_cb 1) * (max c_c⁻¹ 1) * ((N_a : ℝ) + 1) ^ N_a
  let r : ℝ := 2 * |u|
  have hr0 : 0 ≤ r := by dsimp only [r]; positivity
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hC_tot : 0 < C_tot := by dsimp only [C_tot]; positivity
  have hsig_dom : Summable (fun s : Σ k : ℕ, Fin (k + 1) ↦
      C_tot * ((s.1 : ℝ) + 1) ^ ((N_a : ℝ) + E) * r ^ s.1) := by
    refine (summable_sigma_of_nonneg (fun _ ↦ by positivity)).mpr
      ⟨fun k ↦ (hasSum_fintype _).summable, ?_⟩
    simp only [tsum_fintype, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    let K : ℕ := Nat.ceil (N_a + E + 1)
    have hK : (N_a : ℝ) + E + 1 ≤ (K : ℝ) := Nat.le_ceil _
    refine Summable.of_norm_bounded_eventually_nat
      ((summable_rpow_mul_pow_of_lt_one (K : ℝ) hr0 hr1).mul_left (C_tot * (2 : ℝ) ^ K)) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    have h2k : ((k : ℝ) + 1) ^ ((N_a : ℝ) + E + 1) ≤ (2 : ℝ) ^ K * (k : ℝ) ^ K := by
      calc
        ((k : ℝ) + 1) ^ ((N_a : ℝ) + E + 1) ≤ (2 * (k : ℝ)) ^ ((N_a : ℝ) + E + 1) :=
          Real.rpow_le_rpow (by positivity) (by linarith [hk1]) (by dsimp only [E]; positivity)
        _ ≤ (2 * (k : ℝ)) ^ (K : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [hk1]) hK
        _ = (2 : ℝ) ^ K * (k : ℝ) ^ K := by rw [Real.rpow_natCast, mul_pow]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      ((k + 1 : ℕ) : ℝ) * (C_tot * ((k : ℝ) + 1) ^ ((N_a : ℝ) + E) * r ^ k)
          = C_tot * (((k : ℝ) + 1) ^ ((N_a : ℝ) + E + 1) * r ^ k) := by
              push_cast
              rw [show (N_a : ℝ) + E + 1 = ((N_a : ℝ) + E) + 1 by ring,
                Real.rpow_add_one (by positivity)]; ring
      _ ≤ C_tot * (((2 : ℝ) ^ K * (k : ℝ) ^ K) * r ^ k) := by gcongr
      _ = (C_tot * (2 : ℝ) ^ K) * ((k : ℝ) ^ (K : ℝ) * r ^ k) := by rw [Real.rpow_natCast]; ring
  refine Summable.of_norm ?_
  rw [← pfaffSigmaEquiv.summable_iff]
  refine hsig_dom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ⟨k, ⟨m, hm⟩⟩ ↦ ?_)
  have hmk : m ≤ k := Nat.lt_succ_iff.mp hm
  dsimp only [pfaffSigmaEquiv, Function.comp_def, Equiv.coe_fn_mk]; rw [Nat.add_sub_of_le hmk]
  have ha_div : |(ascPochhammer ℝ k).eval a| / (k ! : ℝ) ≤
      ((N_a : ℝ) + 1) ^ N_a * ((k : ℝ) + 1) ^ N_a := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr k.factorial_pos)]
    have h1 := (ascPochhammer_and_deriv_abs_le k N_a hNa1 (Nat.le_ceil (|a| + 1))).1
    have h2 : (N_a : ℝ) + (k : ℝ) ≤ ((N_a : ℝ) + 1) * ((k : ℝ) + 1) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) N_a, Nat.cast_nonneg (α := ℝ) k]
    calc
      |(ascPochhammer ℝ k).eval a| ≤ (k ! : ℝ) * ((N_a : ℝ) + (k : ℝ)) ^ N_a := h1
      _ ≤ (k ! : ℝ) * (((N_a : ℝ) + 1) * ((k : ℝ) + 1)) ^ N_a := by gcongr
      _ = ((N_a : ℝ) + 1) ^ N_a * ((k : ℝ) + 1) ^ N_a * (k ! : ℝ) := by rw [mul_pow]; ring
  have hchoose_le : (k ! : ℝ) / ((m ! : ℝ) * ((k - m)! : ℝ)) ≤ (2 : ℝ) ^ k := by
    have hcast : ((k.choose m * m ! * (k - m)! : ℕ) : ℝ) = (k ! : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmk
    push_cast at hcast
    rw [show (k ! : ℝ) / ((m ! : ℝ) * ((k - m)! : ℝ)) = (k.choose m : ℝ) by
      rw [← hcast]; field_simp [Nat.cast_ne_zero.mpr m.factorial_ne_zero,
        Nat.cast_ne_zero.mpr (k - m).factorial_ne_zero]]
    have hle_sum : k.choose m ≤ ∑ i ∈ Finset.range (k + 1), k.choose i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hmk))
    exact_mod_cast hle_sum.trans (Nat.sum_range_choose k).le
  have hratio_m : |(ascPochhammer ℝ m).eval (c - b)| / |(ascPochhammer ℝ m).eval c| ≤
      (max C_cb 1) * (max c_c⁻¹ 1) * ((k : ℝ) + 1) ^ E := by
    cases m with
    | zero =>
      simp only [ascPochhammer_zero, eval_one, abs_one, div_self one_ne_zero]
      have h12 : (1 : ℝ) ≤ max C_cb 1 * max c_c⁻¹ 1 :=
        one_le_mul_of_one_le_of_one_le (le_max_right _ _) (le_max_right _ _)
      have h3 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ E :=
        Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) (le_max_right _ _)
      exact one_le_mul_of_one_le_of_one_le h12 h3
    | succ m' =>
      have hm1_pos : (0 : ℝ) < ((m' + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
      have hm1_le : ((m' + 1 : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hmk
      have hfac_ne : (((m' + 1)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      calc
        |(ascPochhammer ℝ (m' + 1)).eval (c - b)| / |(ascPochhammer ℝ (m' + 1)).eval c|
            ≤ (C_cb * ((m' ! : ℕ) : ℝ) * ((m' + 1 : ℕ) : ℝ) ^ |c - b|) /
                (c_c * ((m' ! : ℕ) : ℝ) * ((m' + 1 : ℕ) : ℝ) ^ c) := by
              refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
              · calc
                  |(ascPochhammer ℝ (m' + 1)).eval (c - b)|
                      ≤ C_cb * (((m' + 1 - 1)! : ℕ) : ℝ) * ((m' + 1 : ℕ) : ℝ) ^ (c - b) :=
                        hCcb (m' + 1) (Nat.succ_pos _)
                  _ ≤ C_cb * ((m' ! : ℕ) : ℝ) * ((m' + 1 : ℕ) : ℝ) ^ |c - b| := by
                        simp only [Nat.add_sub_cancel]
                        gcongr
                        · exact Nat.one_le_cast.mpr (Nat.succ_pos _)
                        · exact le_abs_self _
              · simpa only [Nat.add_sub_cancel] using hcc (m' + 1) (Nat.succ_pos _)
        _ = (C_cb * c_c⁻¹) * ((m' + 1 : ℕ) : ℝ) ^ (|c - b| - c) := by
              have hm_fac : ((m' ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
              rw [Real.rpow_sub hm1_pos]; field_simp [hm_fac, hcc_pos.ne']
        _ ≤ ((max C_cb 1) * (max c_c⁻¹ 1)) * ((k : ℝ) + 1) ^ E := by
              have hpow := (Real.rpow_le_rpow_of_exponent_le
                (Nat.one_le_cast.mpr (Nat.succ_pos _)) (le_max_left _ _)).trans
                (Real.rpow_le_rpow (z := E) hm1_pos.le hm1_le (le_max_right _ _))
              exact mul_le_mul (mul_le_mul (le_max_left _ _) (le_max_left _ _) (by positivity)
                (by positivity)) hpow (by positivity) (by positivity)
  have hnorm_eq :
      ‖((ascPochhammer ℝ k).eval a * (ascPochhammer ℝ m).eval (c - b) /
          ((ascPochhammer ℝ m).eval c * (m ! : ℝ) * ((k - m)! : ℝ))) *
        (-1 : ℝ) ^ m * u ^ k‖ =
      (|(ascPochhammer ℝ k).eval a| / (k ! : ℝ)) *
        (|(ascPochhammer ℝ m).eval (c - b)| / |(ascPochhammer ℝ m).eval c|) *
        ((k ! : ℝ) / ((m ! : ℝ) * ((k - m)! : ℝ))) * |u| ^ k := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_mul, abs_mul, abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, mul_one, abs_pow,
      abs_of_nonneg (show (0 : ℝ) ≤ (m ! : ℝ) by positivity),
      abs_of_nonneg (show (0 : ℝ) ≤ ((k - m)! : ℝ) by positivity)]
    field_simp [(Nat.cast_ne_zero.mpr k.factorial_ne_zero : (k ! : ℝ) ≠ 0)]
  rw [hnorm_eq]
  calc
    _ ≤ (((N_a : ℝ) + 1) ^ N_a * ((k : ℝ) + 1) ^ N_a) *
          ((max C_cb 1) * (max c_c⁻¹ 1) * ((k : ℝ) + 1) ^ E) * (2 : ℝ) ^ k * |u| ^ k := by gcongr
    _ = C_tot * ((k : ℝ) + 1) ^ ((N_a : ℝ) + E) * r ^ k := by
          dsimp only [C_tot, r]
          rw [Real.rpow_add (by positivity), Real.rpow_natCast, mul_pow]; ring

private lemma ascPochhammer_eval_add_nat (a : ℝ) (m n : ℕ) :
    (ascPochhammer ℝ (m + n)).eval a =
      (ascPochhammer ℝ m).eval a * (ascPochhammer ℝ n).eval (a + (m : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]; push_cast; ring

private lemma real_ordinaryHypergeometric_pfaff_of_half (a b c u : ℝ)
    (hc : ∀ m : ℕ, c + m ≠ 0) (hu : |u| < 1 / 2) :
    ordinaryHypergeometric a b c u =
      (1 - u) ^ (-a) * ordinaryHypergeometric a (c - b) c (-u * (1 - u)⁻¹) := by
  let f : ℕ × ℕ → ℝ := fun p ↦
    ((ascPochhammer ℝ (p.1 + p.2)).eval a * (ascPochhammer ℝ p.1).eval (c - b) /
      ((ascPochhammer ℝ p.1).eval c * (p.1 ! : ℝ) * (p.2 ! : ℝ))) *
      (-1 : ℝ) ^ p.1 * u ^ (p.1 + p.2)
  have hf : Summable f := summable_pfaff_double a b c u hc hu
  have hu1 : |u| < 1 := by linarith
  have h1u_pos : 0 < 1 - u := by linarith [(abs_lt.mp hu1).2]
  have harg_lt1 : |-u * (1 - u)⁻¹| < 1 := by
    rw [abs_mul, abs_neg, abs_inv, abs_of_pos h1u_pos, mul_inv_lt_iff₀ h1u_pos]
    linarith [(abs_lt.mp hu).1, (abs_lt.mp hu).2]
  have hrow : ∀ m : ℕ, HasSum (fun n ↦ f (m, n)) ((1 - u) ^ (-a) *
      (ordinaryHypergeometricCoefficient a (c - b) c m * (-u * (1 - u)⁻¹) ^ m)) := fun m ↦ by
    have hbin : HasSum (fun n : ℕ ↦ ((ascPochhammer ℝ n).eval (a + (m : ℝ)) / (n ! : ℝ)) * u ^ n)
        ((1 - u) ^ (-(a + (m : ℝ)))) := by
      have h0 := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := a + (m : ℝ)) hu1
      rw [one_div, ← Real.rpow_neg h1u_pos.le] at h0
      refine h0.congr_fun fun n ↦ ?_
      have hmc := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (a + (m : ℝ)) n
      rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hmc
      rw [← hmc, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]
    have hcoeff : ((1 - u) ^ (-a) *
        (ordinaryHypergeometricCoefficient a (c - b) c m * (-u * (1 - u)⁻¹) ^ m)) =
        (ordinaryHypergeometricCoefficient a (c - b) c m * (-1 : ℝ) ^ m * u ^ m) *
          ((1 - u) ^ (-(a + (m : ℝ)))) := by
      have hpow1 : (1 - u) ^ (-(a + (m : ℝ))) = (1 - u) ^ (-a) * ((1 - u)⁻¹) ^ m := by
        rw [show -(a + (m : ℝ)) = -a + -((m : ℕ) : ℝ) by ring, Real.rpow_add h1u_pos]
        simp only [Real.rpow_neg h1u_pos.le, Real.rpow_natCast, inv_pow]
      rw [hpow1, show -u * (1 - u)⁻¹ = (-1 : ℝ) * u * (1 - u)⁻¹ by ring, mul_pow, mul_pow]; ring
    rw [hcoeff]
    refine (hbin.mul_left _).congr_fun fun n ↦ ?_
    simp only [f, ordinaryHypergeometricCoefficient, ascPochhammer_eval_add_nat, pow_add,
      div_eq_mul_inv, mul_inv]; ring
  have hsum_rhs : ∑' p : ℕ × ℕ, f p =
      (1 - u) ^ (-a) * ordinaryHypergeometric a (c - b) c (-u * (1 - u)⁻¹) := by
    rw [hf.tsum_prod, show (fun m ↦ ∑' n, f (m, n)) = fun m ↦ (1 - u) ^ (-a) *
      (ordinaryHypergeometricCoefficient a (c - b) c m * (-u * (1 - u)⁻¹) ^ m) from
      funext fun m ↦ (hrow m).tsum_eq, tsum_mul_left,
      (hasSum_ordinaryHypergeometric a (c - b) c
        (by simpa [Real.norm_eq_abs] using harg_lt1)).tsum_eq]
  have hsum_lhs : ∑' p : ℕ × ℕ, f p = ordinaryHypergeometric a b c u := by
    have hs_sig : Summable (fun s : Σ k : ℕ, Fin (k + 1) ↦ f (pfaffSigmaEquiv s)) :=
      pfaffSigmaEquiv.summable_iff.mpr hf
    rw [← pfaffSigmaEquiv.tsum_eq f, hs_sig.tsum_sigma,
      (hasSum_ordinaryHypergeometric a b c (by simpa [Real.norm_eq_abs] using hu1)).tsum_eq.symm]
    refine tsum_congr fun k ↦ ?_
    have hchu := ordinaryHypergeometric_neg_natCast_one k (c - b) fun j _ ↦ hc j
    rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq,
      tsum_eq_sum (s := Finset.range (k + 1)) (fun n hn ↦ by
        have hk_lt_n : k < n := by rw [Finset.mem_range, not_lt] at hn; omega
        rw [ascPochhammer_eval_neg_natCast_of_lt hk_lt_n]; simp),
      show c - (c - b) = b by ring, ← Fin.sum_univ_eq_sum_range] at hchu
    have hck_ne : (ascPochhammer ℝ k).eval c ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩
      exact hc j (by linear_combination hj)
    have hdiag : ∀ i : Fin (k + 1), f (pfaffSigmaEquiv ⟨k, i⟩) =
        ((ascPochhammer ℝ k).eval a / (k ! : ℝ) * u ^ k) *
          (((i.val ! : ℝ)⁻¹ * (ascPochhammer ℝ i.val).eval (-(k : ℝ)) *
            (ascPochhammer ℝ i.val).eval (c - b) *
            ((ascPochhammer ℝ i.val).eval c)⁻¹) • (1 : ℝ) ^ i.val) := fun ⟨m, hm⟩ ↦ by
      have hmk : m ≤ k := Nat.lt_succ_iff.mp hm
      have hneg_m : (k ! : ℝ)⁻¹ * ((m ! : ℝ)⁻¹ * (ascPochhammer ℝ m).eval (-(k : ℝ))) =
          (-1 : ℝ) ^ m * ((m ! : ℝ)⁻¹ * ((k - m)! : ℝ)⁻¹) := by
        rw [ascPochhammer_eval_neg_eq_descPochhammer ℝ (k : ℝ) m,
          descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
        have hcast : (m ! : ℝ) * (k.choose m : ℝ) * ((k - m)! : ℝ) = (k ! : ℝ) := by
          exact_mod_cast (by linarith [Nat.choose_mul_factorial_mul_factorial hmk] :
            m ! * k.choose m * (k - m)! = k !)
        rw [Nat.cast_mul, ← hcast]; field_simp [Nat.cast_ne_zero.mpr m.factorial_ne_zero,
          Nat.cast_ne_zero.mpr (k - m).factorial_ne_zero,
          Nat.cast_ne_zero.mpr (Nat.choose_pos hmk).ne']
      simp only [pfaffSigmaEquiv, f, Equiv.coe_fn_mk, Nat.add_sub_of_le hmk,
        smul_eq_mul, one_pow, mul_one, div_eq_mul_inv, mul_inv]
      linear_combination (ascPochhammer ℝ k).eval a * u ^ k * (ascPochhammer ℝ m).eval (c - b) *
        ((ascPochhammer ℝ m).eval c)⁻¹ * hneg_m.symm
    simp_rw [hdiag, tsum_fintype]; rw [← Finset.mul_sum, hchu]
    simp only [ordinaryHypergeometricCoefficient]
    field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero, hck_ne]
  exact hsum_lhs.symm.trans hsum_rhs

private lemma real_ordinaryHypergeometric_pfaff (a b c u : ℝ)
    (hc : ∀ m : ℕ, c + m ≠ 0) (hu1 : |u| < 1) (hu2 : |u * (1 - u)⁻¹| < 1) :
    ordinaryHypergeometric a b c u =
      (1 - u) ^ (-a) * ordinaryHypergeometric a (c - b) c (-u * (1 - u)⁻¹) := by
  have h1u : 0 < 1 - u := by linarith [(abs_lt.mp hu1).2]
  rw [abs_mul, abs_inv, abs_of_pos h1u, mul_inv_lt_iff₀ h1u] at hu2
  have hu_mem : u ∈ Set.Ioo (-1 : ℝ) (1 / 2) := ⟨(abs_lt.mp hu1).1, by linarith [(abs_lt.mp hu2).2]⟩
  have hf_an : AnalyticOnNhd ℝ (fun z : ℝ ↦ ordinaryHypergeometric a b c z)
      (Set.Ioo (-1) (1 / 2)) :=
    (TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ a b c).mono fun z hz ↦ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨hz.1, hz.2.trans (by norm_num)⟩
  have hg_an : AnalyticOnNhd ℝ
      (fun z : ℝ ↦ (1 - z) ^ (-a) * ordinaryHypergeometric a (c - b) c (-z * (1 - z)⁻¹))
      (Set.Ioo (-1) (1 / 2)) := fun z hz ↦ by
    have h1z_pos : 0 < 1 - z := by linarith [hz.2]
    have hsub_an : AnalyticAt ℝ (fun w : ℝ ↦ 1 - w) z := analyticAt_const.sub analyticAt_id
    have hrpow_an : AnalyticAt ℝ (fun w : ℝ ↦ (1 - w) ^ (-a)) z := by
      have hrew : (fun w : ℝ ↦ (1 - w) ^ (-a)) =ᶠ[𝓝 z]
          fun w : ℝ ↦ Real.exp (Real.log (1 - w) * (-a)) :=
        ((continuousAt_const.sub continuousAt_id).tendsto.eventually (lt_mem_nhds h1z_pos)).mono
          fun w hw ↦ Real.rpow_def_of_pos hw (-a)
      exact (((analyticAt_log h1z_pos).comp hsub_an).mul analyticAt_const).rexp.congr hrew.symm
    have harg_lt1 : |-z * (1 - z)⁻¹| < 1 := by
      rw [abs_mul, abs_neg, abs_inv, abs_of_pos h1z_pos, mul_inv_lt_iff₀ h1z_pos]
      exact abs_lt.mpr ⟨by linarith [hz.1, hz.2], by linarith [hz.2]⟩
    exact hrpow_an.mul (AnalyticAt.comp (g := ordinaryHypergeometric a (c - b) c)
      (TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ a (c - b) c (-z * (1 - z)⁻¹)
        (by simpa [Metric.mem_ball, Real.dist_eq] using harg_lt1))
      (analyticAt_id.neg.mul (hsub_an.inv h1z_pos.ne')))
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℝ), ordinaryHypergeometric a b c z =
      (1 - z) ^ (-a) * ordinaryHypergeometric a (c - b) c (-z * (1 - z)⁻¹) :=
    (Filter.eventually_mem_set.mpr (nhdsWithin_le_nhds
      ((Metric.isOpen_ball : IsOpen (Metric.ball (0 : ℝ) (1 / 2))).mem_nhds
        (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))))).frequently.mono fun z hz ↦
      real_ordinaryHypergeometric_pfaff_of_half a b c z hc
        (by simpa [Metric.mem_ball, Real.dist_eq] using hz)
  exact hf_an.eqOn_of_preconnected_of_frequently_eq hg_an isPreconnected_Ioo
    ⟨by norm_num, by norm_num⟩ hfreq hu_mem

/-- Theorem 7.2 (Euler transformation, Eq. (7.32), TeX L686):
for `\Re(\widehat{b}_1) \notin -\mathbb{N}` and `|\widehat{x}| < 1`,
`{}_2F_1(\widehat{a}_1, \widehat{a}_2; \widehat{b}_1; \widehat{x}) =
 (1 - \widehat{x})^{\widehat{b}_1 - \widehat{a}_1 - \widehat{a}_2}
 {}_2F_1(\widehat{b}_1 - \widehat{a}_1, \widehat{b}_1 - \widehat{a}_2; \widehat{b}_1;
   \widehat{x})`. -/
theorem dualGauss_euler_transform (a₁ a₂ b₁ : DualNumber ℝ)
    (hb : ∀ m : ℕ, b₁.fst ≠ -(m : ℝ)) {x : DualNumber ℝ} (hx : dualAbs x < 1) :
    dualGauss a₁ a₂ b₁ x =
      dualPowDual (1 - x) (b₁ - a₁ - a₂) *
        dualGauss (b₁ - a₁) (b₁ - a₂) b₁ x := by
  have hx1 : |x.fst| < 1 := by simpa [dualAbs_def] using hx
  have h1x : 0 < (1 - x).fst := by simp; linarith [(abs_lt.mp hx1).2]
  have hf₁_d : DifferentiableAt ℝ (fun t ↦ (jetParam (1 - x) t) ^ (jetParam (b₁ - a₁ - a₂) t)) 0 :=
    ((hasDerivAt_jetParam (1 - x) 0).rpow (hasDerivAt_jetParam (b₁ - a₁ - a₂) 0)
      (by simpa [jetParam_def] using h1x)).differentiableAt
  have hf₂_d := differentiableAt_jetParam_ordinaryHypergeometric (b₁ - a₁) (b₁ - a₂) b₁ hb hx
  rw [dualGauss_eq_dualJet a₁ a₂ b₁ hb hx, dualJet_dualPowDual h1x,
    dualGauss_eq_dualJet (b₁ - a₁) (b₁ - a₂) b₁ hb hx, dualJet_mul hf₁_d hf₂_d]
  refine dualJet_congr_eventuallyEq ?_
  filter_upwards [eventually_jetParam_abs_lt_one hx,
    eventually_jetParam_add_nat_ne_zero hb] with t hxt hbt
  rw [Real.ordinaryHypergeometric_euler_transform (jetParam a₁ t) (jetParam a₂ t)
    (fun m ↦ by exact_mod_cast hbt m) hxt,
    show jetParam (1 - x) t = 1 - jetParam x t by simp [jetParam_def]; ring,
    show jetParam (b₁ - a₁ - a₂) t = jetParam b₁ t - jetParam a₁ t - jetParam a₂ t by
      simp [jetParam_def]; ring,
    show jetParam (b₁ - a₁) t = jetParam b₁ t - jetParam a₁ t by simp [jetParam_def]; ring,
    show jetParam (b₁ - a₂) t = jetParam b₁ t - jetParam a₂ t by simp [jetParam_def]; ring]

private lemma dualJet_ordinaryHypergeometric_comp {a b c : DualNumber ℝ}
    (hc : ∀ m : ℕ, c.fst ≠ -(m : ℝ)) {g : ℝ → ℝ} {argDeriv : ℝ}
    (hg : HasDerivAt g argDeriv 0) (hg0 : |g 0| < 1) :
    dualJet (fun t ↦ ordinaryHypergeometric (jetParam a t) (jetParam b t) (jetParam c t) (g t)) =
      dualGauss a b c (inl (g 0) + inr argDeriv) ∧
    DifferentiableAt ℝ
      (fun t ↦ ordinaryHypergeometric (jetParam a t) (jetParam b t) (jetParam c t) (g t)) 0 := by
  let z : DualNumber ℝ := inl (g 0) + inr argDeriv
  have hz : dualAbs z < 1 := by simpa [dualAbs_def, z] using hg0
  obtain ⟨hgauss_eq, hf₂_d⟩ := dualGauss_eq_dualJet_and_diff a b c hc hz
  rw [hgauss_eq]
  let f₁ : ℝ → ℝ := fun t ↦
    ordinaryHypergeometric (jetParam a t) (jetParam b t) (jetParam c t) (g t)
  let f₂ : ℝ → ℝ := fun t ↦
    ordinaryHypergeometric (jetParam a t) (jetParam b t) (jetParam c t) (jetParam z t)
  let ψ : ℝ → ℝ := fun t ↦ g t - jetParam z t
  have hψ0 : ψ 0 = 0 := by simp [ψ, z, jetParam_def]
  have hz_d : HasDerivAt (jetParam z) argDeriv 0 := by simpa [z] using hasDerivAt_jetParam z 0
  have hψ_d : HasDerivAt ψ 0 0 := by
    convert hg.sub hz_d using 1
    ring
  let r₀ : ℝ := (|g 0| + 1) / 2
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith [abs_nonneg (g 0)]
  have hr₀_lt1 : r₀ < 1 := by dsimp only [r₀]; linarith
  have hg_ev : ∀ᶠ t in 𝓝 (0 : ℝ), |g t| ≤ r₀ :=
    (hg.continuousAt.abs.eventually_lt continuousAt_const (by dsimp only [r₀]; linarith)).mono
      fun _ h ↦ h.le
  have hz_ev : ∀ᶠ t in 𝓝 (0 : ℝ), |jetParam z t| ≤ r₀ :=
    ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).abs.eventually_lt
      continuousAt_const (by dsimp only [r₀, z, jetParam_def]; simp; linarith)).mono fun _ h ↦ h.le
  let N₁ : ℕ := Nat.ceil (|a.fst| + |a.snd| + 1)
  let N₂ : ℕ := Nat.ceil (|b.fst| + |b.snd| + 1)
  have hN1 : 1 ≤ N₁ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hN2 : 1 ≤ N₂ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  obtain ⟨M, μ, C_b, δ_c, hμ_pos, _, hCb_pos, hδ_c, _, hc_low⟩ :=
    exists_ascPochhammer_lower_bound c hc
  let H : ℝ → ℝ → ℝ := fun t u ↦
    ordinaryHypergeometric (jetParam a t) (jetParam b t) (jetParam c t) u
  let ck : ℝ → ℕ → ℝ := fun t k ↦
    realHypergeomCoeff ![jetParam a t, jetParam b t] ![jetParam c t] k
  let w : ℕ → ℝ := fun k ↦
    C_b⁻¹ * ((N₁ + k : ℝ) ^ N₁ * (N₂ + k : ℝ) ^ N₂ * (k : ℝ) ^ M) * ((k : ℝ) * r₀ ^ (k - 1))
  have hw_sum : Summable w := by
    have h1 := summable_rpow_mul_pow_of_lt_one ((N₁ + N₂ + M + 1 : ℕ) : ℝ) hr₀_pos.le hr₀_lt1
    refine Summable.of_norm_bounded_eventually_nat
      (h1.mul_left (C_b⁻¹ * ((N₁ + 1 : ℝ) ^ N₁ * (N₂ + 1 : ℝ) ^ N₂ * r₀⁻¹))) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hN1k : (N₁ : ℝ) + (k : ℝ) ≤ ((N₁ : ℝ) + 1) * (k : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) N₁, (Nat.one_le_cast.mpr hk : (1 : ℝ) ≤ k)]
    have hN2k : (N₂ : ℝ) + (k : ℝ) ≤ ((N₂ : ℝ) + 1) * (k : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) N₂, (Nat.one_le_cast.mpr hk : (1 : ℝ) ≤ k)]
    have hrpow : r₀ ^ (k - 1) = r₀⁻¹ * r₀ ^ k := by
      conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']; field_simp [hr₀_pos.ne']
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [w]; positivity)]; dsimp only [w]
    have h2 : C_b⁻¹ * ((N₁ + k : ℝ) ^ N₁ * (N₂ + k : ℝ) ^ N₂ * (k : ℝ) ^ M) *
        ((k : ℝ) * r₀ ^ (k - 1)) ≤
        C_b⁻¹ * ((((N₁ : ℝ) + 1) * (k : ℝ)) ^ N₁ * (((N₂ : ℝ) + 1) * (k : ℝ)) ^ N₂ *
          (k : ℝ) ^ M) * ((k : ℝ) * (r₀⁻¹ * r₀ ^ k)) := by rw [hrpow]; gcongr
    refine h2.trans_eq ?_
    rw [Real.rpow_natCast, mul_pow, mul_pow, pow_add, pow_add, pow_add, pow_one]; ring
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < min 1 δ_c :=
    continuous_abs.continuousAt.eventually_lt continuousAt_const
      (by simp only [abs_zero]; positivity)
  have hlip : ∀ᶠ t in 𝓝 (0 : ℝ), |f₁ t - f₂ t| ≤ (∑' k, w k) * |ψ t| := by
    filter_upwards [hg_ev, hz_ev, hsmall] with t hgt hzt ht
    have ht1 : |t| ≤ 1 := (lt_of_lt_of_le ht (min_le_left _ _)).le
    obtain ⟨hc_fac, hc_poch⟩ := hc_low t (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact lt_of_lt_of_le ht (min_le_right _ _))
    have ha_le : |jetParam a t| + 1 ≤ N₁ :=
      (by linarith [jetParam_abs_le a ht1] : |jetParam a t| + 1 ≤ |a.fst| + |a.snd| + 1).trans
        (Nat.le_ceil _)
    have hb_le : |jetParam b t| + 1 ≤ N₂ :=
      (by linarith [jetParam_abs_le b ht1] : |jetParam b t| + 1 ≤ |b.fst| + |b.snd| + 1).trans
        (Nat.le_ceil _)
    have hs1 := hasSum_ordinaryHypergeometric (jetParam a t) (jetParam b t) (jetParam c t)
      (by simpa [Real.norm_eq_abs] using hgt.trans_lt hr₀_lt1)
    have hs2 := hasSum_ordinaryHypergeometric (jetParam a t) (jetParam b t) (jetParam c t)
      (by simpa [Real.norm_eq_abs] using hzt.trans_lt hr₀_lt1)
    have hdiff_eq : f₁ t - f₂ t = ∑' k, ck t k * ((g t) ^ k - (jetParam z t) ^ k) := by
      dsimp only [f₁, f₂]
      rw [← hs1.tsum_eq, ← hs2.tsum_eq, ← hs1.summable.tsum_sub hs2.summable]
      exact tsum_congr fun k ↦ by
        simp [ck, ordinaryHypergeometricCoefficient, realHypergeomCoeff_def]; ring
    rw [hdiff_eq]
    have hterm_le : ∀ k : ℕ, ‖ck t k * ((g t) ^ k - (jetParam z t) ^ k)‖ ≤ w k * |ψ t| := fun k ↦ by
      cases k with
      | zero => simp [w]
      | succ k' =>
        let k := k' + 1
        have hcoeff_le := realHypergeomCoeff_gauss_bound hN1 hN2 hCb_pos (Nat.succ_pos k')
          ha_le hb_le (hc_poch k)
        have hpow_le : |(g t) ^ k - (jetParam z t) ^ k| ≤ |ψ t| * ((k : ℝ) * r₀ ^ (k - 1)) := by
          rw [← geom_sum₂_mul (g t) (jetParam z t) k, abs_mul, mul_comm]
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun j hj ↦ ?_).trans_eq
              (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))) (abs_nonneg _)
          have hj_le : j ≤ k - 1 := by have := Finset.mem_range.mp hj; omega
          rw [abs_mul, abs_pow, abs_pow]
          exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hgt j)
            (pow_le_pow_left₀ (abs_nonneg _) hzt (k - 1 - j)) (by positivity)
            (by positivity)).trans_eq (by rw [← pow_add, Nat.add_sub_of_le hj_le])
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul hcoeff_le hpow_le (abs_nonneg _) (by positivity)).trans_eq
          (by dsimp only [w]; ring)
    have hnorm_sum : Summable (fun k ↦ ‖ck t k * ((g t) ^ k - (jetParam z t) ^ k)‖) :=
      (hw_sum.mul_right |ψ t|).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans
      ((hnorm_sum.tsum_le_tsum hterm_le (hw_sum.mul_right |ψ t|)).trans_eq tsum_mul_right)
  have hdiff_d : HasDerivAt (fun t ↦ f₁ t - f₂ t) 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h0 : f₁ 0 - f₂ 0 = 0 := by simp [f₁, f₂, z, jetParam_def]
    simp only [zero_add, h0, sub_zero, smul_eq_mul]
    have hψ_tendsto : Tendsto (fun t : ℝ ↦ (∑' k, w k) * |t⁻¹ * ψ t|) (𝓝[≠] 0) (𝓝 0) := by
      have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp hψ_d).norm
      simp only [zero_add, hψ0, sub_zero, smul_eq_mul, Real.norm_eq_abs] at h1
      simpa using h1.const_mul (∑' k, w k)
    refine squeeze_zero_norm' ?_ hψ_tendsto
    filter_upwards [nhdsWithin_le_nhds hlip] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans_eq (by ring)
  have hf₁_d : HasDerivAt f₁ (deriv f₂ 0) 0 := by
    have hsum_f : (fun t ↦ f₂ t + (f₁ t - f₂ t)) = f₁ := by ext t; ring
    have hsum_d : deriv f₂ 0 + 0 = deriv f₂ 0 := add_zero _
    rw [← hsum_f, ← hsum_d]; exact hf₂_d.hasDerivAt.add hdiff_d
  refine ⟨?_, hf₁_d.differentiableAt⟩
  apply TrivSqZeroExt.ext
  · dsimp only [f₁, f₂, z]; simp [dualJet_def, jetParam_def]
  · simp only [dualJet_def, snd_add, snd_inl, snd_inr, zero_add]; exact hf₁_d.deriv

/-- Theorem 7.2 (Pfaff transformation, Eq. (7.31), TeX L683):
for `\Re(\widehat{b}_1) \notin -\mathbb{N}`, `|\widehat{x}| < 1`, and
`|\widehat{x} (1 - \widehat{x})^{-1}| < 1`,
`{}_2F_1(\widehat{a}_1, \widehat{a}_2; \widehat{b}_1; \widehat{x}) =
 (1 - \widehat{x})^{-\widehat{a}_1}
 {}_2F_1(\widehat{a}_1, \widehat{b}_1 - \widehat{a}_2; \widehat{b}_1;
   -\widehat{x} (1 - \widehat{x})^{-1})`. -/
theorem dualGauss_pfaff_transform (a₁ a₂ b₁ : DualNumber ℝ)
    (hb : ∀ m : ℕ, b₁.fst ≠ -(m : ℝ)) {x : DualNumber ℝ}
    (hx : dualAbs x < 1) (hx' : dualAbs (x * (1 - x)⁻¹) < 1) :
    dualGauss a₁ a₂ b₁ x =
      dualPowDual (1 - x) (-a₁) *
        dualGauss a₁ (b₁ - a₂) b₁ (-x * (1 - x)⁻¹) := by
  have hx1 : |x.fst| < 1 := by simpa [dualAbs_def] using hx
  have h1x : 0 < (1 - x).fst := by simp; linarith [(abs_lt.mp hx1).2]
  let y : DualNumber ℝ := -x * (1 - x)⁻¹
  have hy_abs : |x.fst * (1 - x.fst)⁻¹| < 1 := by simpa [dualAbs_def, y] using hx'
  let g : ℝ → ℝ := fun t ↦ -jetParam x t * (1 - jetParam x t)⁻¹
  have hg_d : HasDerivAt g y.snd 0 := by
    have h1 := (hasDerivAt_jetParam x 0).neg.mul
      (((hasDerivAt_jetParam x 0).const_sub (1 : ℝ)).inv (by simpa [jetParam_def] using h1x.ne'))
    convert h1 using 1
    simp only [y, jetParam_def, Pi.inv_apply, Pi.neg_apply, zero_mul, add_zero, dual_snd_mul,
      fst_neg, snd_neg, dual_fst_inv, dual_snd_inv, dual_fst_sub, dual_snd_sub, fst_one, snd_one,
      zero_sub]
    field_simp [h1x.ne']; ring
  have hg0 : |g 0| < 1 := by
    simpa [g, jetParam_def,
      show -x.fst * (1 - x.fst)⁻¹ = -(x.fst * (1 - x.fst)⁻¹) by ring, abs_neg] using hy_abs
  have hy_decomp : inl (g 0) + inr y.snd = y := by
    rw [show g 0 = y.fst by simp [g, y, jetParam_def], ← dual_eq_inl_add_inr y]
  have hf₁_d : DifferentiableAt ℝ (fun t ↦ (jetParam (1 - x) t) ^ (jetParam (-a₁) t)) 0 :=
    ((hasDerivAt_jetParam (1 - x) 0).rpow (hasDerivAt_jetParam (-a₁) 0)
      (by simpa [jetParam_def] using h1x)).differentiableAt
  obtain ⟨hg₂_eq, hg₂_d⟩ :=
    dualJet_ordinaryHypergeometric_comp (a := a₁) (b := b₁ - a₂) (c := b₁) hb hg_d hg0
  rw [hy_decomp] at hg₂_eq
  have hy_ev : ∀ᶠ t in 𝓝 (0 : ℝ), |jetParam x t * (1 - jetParam x t)⁻¹| < 1 :=
    ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).mul
      ((continuousAt_const.sub (continuousAt_const.add
        (continuousAt_id.mul continuousAt_const))).inv₀
        (fun h0 ↦ h1x.ne' (by simpa [jetParam_def] using h0)))).abs.eventually_lt
      continuousAt_const (by simpa [jetParam_def] using hy_abs)
  rw [dualGauss_eq_dualJet a₁ a₂ b₁ hb hx, dualJet_dualPowDual h1x,
    ← hg₂_eq, dualJet_mul hf₁_d hg₂_d]
  refine dualJet_congr_eventuallyEq ?_
  filter_upwards [eventually_jetParam_abs_lt_one hx,
    eventually_jetParam_add_nat_ne_zero hb, hy_ev] with t hxt hbt hyt2
  rw [real_ordinaryHypergeometric_pfaff (jetParam a₁ t) (jetParam a₂ t) (jetParam b₁ t)
    (jetParam x t) (fun m ↦ by exact_mod_cast hbt m) hxt hyt2,
    show jetParam (1 - x) t = 1 - jetParam x t by simp [jetParam_def]; ring,
    show jetParam (-a₁) t = -jetParam a₁ t by simp [jetParam_def]; ring,
    show jetParam (b₁ - a₂) t = jetParam b₁ t - jetParam a₂ t by simp [jetParam_def]; ring]

/-! ### 7. Compiling Counterexamples for Formalization Notes (`README.md#formalization-notes`) -/

private lemma dual_pow_snd_one_add_inr (k : ℕ) :
    ((inl (1 : ℝ) + inr (1 : ℝ)) ^ k).snd = (k : ℝ) := by
  have hfst : ∀ n : ℕ, ((inl (1 : ℝ) + inr (1 : ℝ)) ^ n).fst = 1 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ihn => rw [pow_succ, dual_fst_mul, ihn]; simp
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, dual_snd_mul, ih, hfst]; simp; ring

private lemma not_summable_gauss_unit_circle_counterexample :
    ¬ Summable (fun k : ℕ ↦
      (dualHypergeomCoeff ![1, 1] ![inl (5 / 2)] k * (inl (1 : ℝ) + inr (1 : ℝ)) ^ k).snd) := by
  have hpoch_pos : ∀ k : ℕ, 0 < (ascPochhammer ℝ k).eval (5 / 2) := fun k ↦ by
    induction k with
    | zero => simp
    | succ n ihn => rw [ascPochhammer_succ_eval]; exact mul_pos ihn (by positivity)
  have hpoch_le : ∀ k : ℕ, 2 * (ascPochhammer ℝ k).eval (5 / 2) ≤ ((k + 2)! : ℝ) := fun k ↦ by
    induction k with
    | zero => simp [Nat.factorial]
    | succ n ih =>
      rw [ascPochhammer_succ_eval, show n + 1 + 2 = (n + 2) + 1 by omega,
        Nat.factorial_succ, Nat.cast_mul]
      push_cast; nlinarith [hpoch_pos n]
  have ha1 : ∀ k : ℕ, (ascPochhammer (DualNumber ℝ) k).eval (1 : DualNumber ℝ) = inl (k ! : ℝ) := by
    intro k; induction k with
    | zero => simp
    | succ n ihn =>
      rw [ascPochhammer_succ_eval, ihn, Nat.factorial_succ, Nat.cast_mul]
      ext <;> simp [mul_comm, add_comm]
  have hb1 : ∀ k : ℕ, (ascPochhammer (DualNumber ℝ) k).eval (inl (5 / 2 : ℝ)) =
      inl ((ascPochhammer ℝ k).eval (5 / 2)) := fun k ↦ by
    induction k with
    | zero => simp
    | succ n ihn => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ihn]; ext <;> simp
  intro hsum
  have hterm : ∀ k : ℕ,
      (dualHypergeomCoeff ![1, 1] ![inl (5 / 2)] k * (inl (1 : ℝ) + inr (1 : ℝ)) ^ k).snd =
        (k : ℝ) * (k ! : ℝ) / (ascPochhammer ℝ k).eval (5 / 2) := fun k ↦ by
    have hcoeff : dualHypergeomCoeff ![1, 1] ![inl (5 / 2)] k =
        inl ((k ! : ℝ) / (ascPochhammer ℝ k).eval (5 / 2)) := by
      apply TrivSqZeroExt.ext
      · simp only [dualHypergeomCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [ha1, hb1]; simp only [fst_mul, fst_inv, fst_inl, div_eq_mul_inv]
        field_simp [(Nat.cast_ne_zero.mpr k.factorial_ne_zero : (k ! : ℝ) ≠ 0),
          (hpoch_pos k).ne']
      · simp [dualHypergeomCoeff_def, Fin.prod_univ_two, ha1, hb1]
    rw [hcoeff, dual_snd_mul, fst_inl, snd_inl, zero_mul, add_zero, dual_pow_snd_one_add_inr]; ring
  simp_rw [hterm] at hsum
  have hlow : ∀ k : ℕ, 1 ≤ k →
      (1 / 2 : ℝ) * ((k + 2 : ℝ)⁻¹) ≤
        (k : ℝ) * (k ! : ℝ) / (ascPochhammer ℝ k).eval (5 / 2) := fun k hk ↦ by
    have hfact_eq : ((k + 2)! : ℝ) = (k ! : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) := by
      have hnat : (k + 2)! = (k + 2) * (k + 1) * k ! := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; ring
      rw [hnat]; push_cast; ring
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by linarith
    calc
      (1 / 2 : ℝ) * ((k + 2 : ℝ)⁻¹)
          = (k + 1 : ℝ) / (2 * ((k + 1 : ℝ) * (k + 2 : ℝ))) := by
              field_simp [hk1_pos.ne', hk2_pos.ne']
      _ ≤ (2 * (k : ℝ)) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [mul_pos hk1_pos hk2_pos]
      _ = (k : ℝ) * (k ! : ℝ) / (((k + 2)! : ℝ) / 2) := by rw [hfact_eq]; field_simp [hk_ne]
      _ ≤ (k : ℝ) * (k ! : ℝ) / (ascPochhammer ℝ k).eval (5 / 2) :=
            div_le_div_of_nonneg_left (by positivity) (hpoch_pos k) (by linarith [hpoch_le k])
  have hharm : Summable (fun k : ℕ ↦ (((k + 3 : ℕ) : ℝ)⁻¹)) :=
    ((summable_nat_add_iff 1).mpr (hsum.mul_left 2)).of_nonneg_of_le
      (fun k ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) fun k ↦ by
        have h := hlow (k + 1) (by omega); push_cast at h ⊢
        linarith [show ((k : ℝ) + 1 + 2)⁻¹ = ((k : ℝ) + 3)⁻¹ by ring_nf]
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 3).mp hharm)

/-- Erratum 1 counterexample (Section 6.1, Theorem 6.1, TeX L439). -/
theorem erratum_unit_circle_threshold_counterexample :
    let a : Fin 2 → DualNumber ℝ := ![1, 1]
    let b : Fin 1 → DualNumber ℝ := ![inl (5 / 2)]
    let x : DualNumber ℝ := inl 1 + inr 1
    0 < (∑ j : Fin 1, (b j).fst) - (∑ i : Fin 2, (a i).fst) ∧
      dualAbs x = 1 ∧
      ¬ Summable (fun k : ℕ ↦ (dualHypergeomCoeff a b k * x ^ k).snd) := by
  dsimp only
  refine ⟨by norm_num, by simp [dualAbs_def], not_summable_gauss_unit_circle_counterexample⟩

/-- Counterexample for Formalization Note 2 (Section 6.1, Eqs. (6.17)–(6.19), TeX L501). -/
theorem erratum_contig_U_power_counterexample :
    let a : Fin 2 → ℝ := ![1, 1]
    let b : Fin 1 → ℝ := ![2]
    (∏ s : Fin 2, (a s - b 0) * (b 0)⁻¹) ≠ (b 0)⁻¹ * ∏ s : Fin 2, (a s - b 0) := by
  norm_num [Fin.prod_univ_two]

/-- Counterexample for Formalization Note 3 (Section 6.1, Theorem 6.2, Eq. (6.23), TeX L525). -/
theorem erratum_euler_Ioi_exponent_counterexample :
    let a₁ : ℝ := 1
    let b₁ : ℝ := 2
    (∫ u in Set.Ioi (0 : ℝ), u ^ (a₁ - 1) * (1 + u) ^ (-a₁ - b₁)) ≠
      ∫ u in Set.Ioi (0 : ℝ), u ^ (a₁ - 1) * (1 + u) ^ (-b₁) := by
  dsimp only
  have h1 : (∫ u in Set.Ioi (0 : ℝ), u ^ ((1 : ℝ) - 1) * (1 + u) ^ (-(1 : ℝ) - 2)) = 1 / 2 := by
    rw [show (fun u : ℝ ↦ u ^ ((1 : ℝ) - 1) * (1 + u) ^ (-(1 : ℝ) - 2)) =
      fun u : ℝ ↦ (u + 1) ^ (-3 : ℝ) by ext u; norm_num [add_comm]]
    have hd : ∀ u ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * (t + 1) ^ (-2 : ℝ)) ((u + 1) ^ (-3 : ℝ)) u :=
      fun u hu ↦ by
        have h1u : 0 < u + 1 := by linarith [Set.mem_Ici.mp hu]
        convert (((hasDerivAt_id u).add_const (1 : ℝ)).rpow_const
          (p := (-2 : ℝ)) (Or.inl h1u.ne')).const_mul (-(1 / 2 : ℝ)) using 1
        · funext t; simp
        · norm_num; ring
    have hlim : Tendsto (fun t : ℝ ↦ -(1 / 2 : ℝ) * (t + 1) ^ (-2 : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := -(1 / 2 : ℝ))).mul
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp
          (tendsto_id.atTop_add tendsto_const_nhds))
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hd
      (fun u hu ↦ Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hu]) _) hlim]; norm_num
  have h2 : (∫ u in Set.Ioi (0 : ℝ), u ^ ((1 : ℝ) - 1) * (1 + u) ^ (-(2 : ℝ))) = 1 := by
    rw [show (fun u : ℝ ↦ u ^ ((1 : ℝ) - 1) * (1 + u) ^ (-(2 : ℝ))) =
      fun u : ℝ ↦ (u + 1) ^ (-2 : ℝ) by ext u; norm_num [add_comm]]
    have hd : ∀ u ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun t : ℝ ↦ -(t + 1) ^ (-1 : ℝ)) ((u + 1) ^ (-2 : ℝ)) u := fun u hu ↦ by
      have h1u : 0 < u + 1 := by linarith [Set.mem_Ici.mp hu]
      convert (((hasDerivAt_id u).add_const (1 : ℝ)).rpow_const
        (p := (-1 : ℝ)) (Or.inl h1u.ne')).neg using 1
      · funext t; simp
      · norm_num
    have hlim : Tendsto (fun t : ℝ ↦ -(t + 1) ^ (-1 : ℝ)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp
        (tendsto_id.atTop_add tendsto_const_nhds)).neg
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hd
      (fun u hu ↦ Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hu]) _) hlim]; norm_num
  rw [h1, h2]; norm_num

/-- Erratum 4 counterexample (Section 7, third integral representation of `₁F₁`, TeX L606):
at `a₁ = 1`, `b₁ = 3`, `x = 1`, the source's unswapped integral formula evaluates to `2`, whereas
the true swapped-exponent integral representation of `{}_1F_1(1; 3; 1)` evaluates to
`2 * Real.exp 1 - 4 ≠ 2`. -/
theorem erratum_confluent_third_integral_counterexample :
    let a₁ : ℝ := 1
    let b₁ : ℝ := 3
    let x : ℝ := 1
    (Real.Gamma b₁ / (Real.Gamma a₁ * Real.Gamma (b₁ - a₁))) * Real.exp x *
        (∫ v in Set.Ioo (0 : ℝ) 1,
          v ^ (a₁ - 1) * (1 - v) ^ (b₁ - a₁ - 1) * Real.exp (-v * x)) ≠
      (Real.Gamma b₁ / (Real.Gamma a₁ * Real.Gamma (b₁ - a₁))) * Real.exp x *
        (∫ v in Set.Ioo (0 : ℝ) 1,
          v ^ (b₁ - a₁ - 1) * (1 - v) ^ (a₁ - 1) * Real.exp (-v * x)) := by
  dsimp only
  have hsrc : (∫ v in Set.Ioo (0 : ℝ) 1,
      v ^ ((1 : ℝ) - 1) * (1 - v) ^ ((3 : ℝ) - 1 - 1) * Real.exp (-v * 1)) =
      Real.exp (-1) := by
    rw [show (fun v : ℝ ↦ v ^ ((1 : ℝ) - 1) * (1 - v) ^ ((3 : ℝ) - 1 - 1) * Real.exp (-v * 1)) =
        fun v : ℝ ↦ (1 - v) * Real.exp (-v) by ext v; norm_num,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hd : ∀ v ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t * Real.exp (-t)) ((1 - v) * Real.exp (-v)) v := fun v _ ↦ by
      convert (hasDerivAt_id' v).mul ((hasDerivAt_neg v).exp) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((continuous_const.sub continuous_id').mul
        (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 1)]
    simp
  have htrue : (∫ v in Set.Ioo (0 : ℝ) 1,
      v ^ ((3 : ℝ) - 1 - 1) * (1 - v) ^ ((1 : ℝ) - 1) * Real.exp (-v * 1)) =
      1 - 2 * Real.exp (-1) := by
    rw [show (fun v : ℝ ↦ v ^ ((3 : ℝ) - 1 - 1) * (1 - v) ^ ((1 : ℝ) - 1) * Real.exp (-v * 1)) =
        fun v : ℝ ↦ v * Real.exp (-v) by ext v; norm_num,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hd : ∀ v ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ -(t + 1) * Real.exp (-t)) (v * Real.exp (-v)) v := fun v _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ -(t + 1)) (-1) v :=
        ((hasDerivAt_id v).add_const (1 : ℝ)).neg
      convert h1.mul ((hasDerivAt_neg v).exp) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_id'.mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 1)]
    simp; ring
  have hgamma : Real.Gamma (3 : ℝ) / (Real.Gamma (1 : ℝ) * Real.Gamma ((3 : ℝ) - 1)) = 2 := by
    have hg3 : Real.Gamma (3 : ℝ) = 2 := by
      rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_two]
      norm_num
    norm_num [hg3, Real.Gamma_two, Real.Gamma_one]
  have hexp_prod : Real.exp (1 : ℝ) * Real.exp (-1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hsrc, htrue, hgamma]
  have hexp_lt : Real.exp (1 : ℝ) < 3 := by
    have h6 : (5 / 6 : ℝ) < Real.exp (-1 / 6) := by
      linarith [Real.add_one_lt_exp (by norm_num : (-1 / 6 : ℝ) ≠ 0)]
    have hinv : Real.exp (1 / 6 : ℝ) * Real.exp (-1 / 6) = 1 := by
      rw [← Real.exp_add]; norm_num
    have hpos6 : 0 < Real.exp (1 / 6 : ℝ) := Real.exp_pos _
    have hlt6 : Real.exp (1 / 6 : ℝ) < 6 / 5 := by nlinarith
    have hpow6 : Real.exp (1 : ℝ) = Real.exp (1 / 6 : ℝ) ^ 6 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hpow6]
    calc
      Real.exp (1 / 6 : ℝ) ^ 6 < (6 / 5 : ℝ) ^ 6 := by gcongr
      _ < 3 := by norm_num
  intro h_eq
  have h1 : 2 * (Real.exp 1 * Real.exp (-1)) =
      2 * Real.exp 1 - 4 * (Real.exp 1 * Real.exp (-1)) := by
    linarith
  rw [hexp_prod] at h1
  linarith

/-- Erratum 5 counterexample (Section 7, unit-circle convergence of `{}_2F_1`, TeX L635). -/
theorem erratum_gauss_unit_circle_threshold_counterexample :
    let a₁ : DualNumber ℝ := 1
    let a₂ : DualNumber ℝ := 1
    let b₁ : DualNumber ℝ := inl (5 / 2)
    let x : DualNumber ℝ := inl 1 + inr 1
    a₁.fst + a₂.fst < b₁.fst ∧
      dualAbs x = 1 ∧
      ¬ Summable (fun k : ℕ ↦ (dualHypergeomCoeff ![a₁, a₂] ![b₁] k * x ^ k).snd) := by
  dsimp only
  refine ⟨by norm_num, by simp [dualAbs_def], not_summable_gauss_unit_circle_counterexample⟩

end Papers.arxiv_2507_19501
