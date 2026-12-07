module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "A Resolvent Approach
   to Generalized Lambert Series and $q$-Series Identities", arXiv:2507.15160 (v2),
   https://arxiv.org/abs/2507.15160. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15160.BilateralKronecker

import PaperLib.NumberTheory.ModularForms.JacobiTheta.TrigTheta
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Section 7.3 Step 3 Kronecker Statement Discrepancies

Explicit complex counterexamples witnessing the three mathematically false Kronecker-type extension
claims in Section 7.3 Step 3 of Ronald Orozco López, *"A Resolvent Approach to Generalized Lambert
Series and $q$-Series Identities"* (`arXiv:2507.15160v2`, `main.tex:914–927`), under standard Lean
axioms.

## Main declarations

* `discrepancy_kronecker_step3_single`, `discrepancy_kronecker_step3_single_unit_disk`:
  single-factor Kronecker extension (`main.tex:915–917`, including open unit disk
  $0 < \lvert\alpha\rvert < 1$).
* `discrepancy_kronecker_step3_double`, `discrepancy_kronecker_step3_double_unit_disk`:
  two-factor Kronecker extension (`main.tex:919–921`, including open unit disk
  $0 < \lvert\alpha\rvert, \lvert\beta\rvert < 1$).
* `discrepancy_kronecker_step3_rogers`, `discrepancy_kronecker_step3_rogers_unit_disk`:
  Rogers-type Kronecker extension (`main.tex:923–926`, including open unit disk
  $0 < \lvert\alpha\rvert < 1$).

## Formalization Notes

All three discrepancies (both at $\alpha = -1, \beta = -2$ and strictly inside the open unit disk
$0 < \lvert\alpha\rvert, \lvert\beta\rvert < 1$) are documented under `## Formalization Notes` and
`## Refuted Key Results` in `README.md`.
-/

public section

namespace Papers.arxiv_2507_15160

/-! ### Private summation and series helpers -/

private lemma summable_prod_mul {ι κ : Type*} {f : ι → ℝ} {g : κ → ℝ}
    (hf : Summable f) (hg : Summable g) : Summable fun p : ι × κ ↦ f p.1 * g p.2 :=
  (hf.norm.mul_of_nonneg hg.norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).of_norm_bounded
    fun p ↦ (norm_mul (f p.1) (g p.2)).le


private lemma negSucc_inj : Function.Injective fun m : ℕ ↦ -(m + 1 : ℤ) :=
  fun _ _ h ↦ Nat.succ.inj (Int.ofNat.inj (neg_inj.mp h))

private lemma summable_int_nat {f : ℤ → ℝ} (hf : Summable f) : Summable fun n : ℕ ↦ f n :=
  hf.comp_injective Int.ofNat_injective

private lemma summable_int_neg {f : ℤ → ℝ} (hf : Summable f) :
    Summable fun m : ℕ ↦ f (-(m + 1 : ℤ)) := hf.comp_injective negSucc_inj

private lemma summable_nn {F : ℤ → ℤ → ℝ} (hF : Summable (Function.uncurry F)) :
    Summable fun p : ℕ × ℕ ↦ F p.1 p.2 :=
  hF.comp_injective (i := fun p : ℕ × ℕ ↦ ((p.1 : ℤ), (p.2 : ℤ))) fun _ _ h ↦
    Prod.ext (Int.natCast_inj.mp (Prod.ext_iff.mp h).1) (Int.natCast_inj.mp (Prod.ext_iff.mp h).2)

private lemma summable_pn {F : ℤ → ℤ → ℝ} (hF : Summable (Function.uncurry F)) :
    Summable (Function.uncurry fun n k : ℕ ↦ F n (-(k + 1 : ℤ))) :=
  hF.comp_injective (i := fun p : ℕ × ℕ ↦ ((p.1 : ℤ), -(p.2 + 1 : ℤ))) fun _ _ h ↦
    Prod.ext (Int.natCast_inj.mp (Prod.ext_iff.mp h).1) (negSucc_inj (Prod.ext_iff.mp h).2)

private lemma summable_np {F : ℤ → ℤ → ℝ} (hF : Summable (Function.uncurry F)) :
    Summable (Function.uncurry fun k n : ℕ ↦ F n (-(k + 1 : ℤ))) :=
  hF.comp_injective (i := fun p : ℕ × ℕ ↦ ((p.2 : ℤ), -(p.1 + 1 : ℤ))) fun _ _ h ↦
    Prod.ext (negSucc_inj (Prod.ext_iff.mp h).2) (Int.natCast_inj.mp (Prod.ext_iff.mp h).1)

private lemma summable_mm {F : ℤ → ℤ → ℝ} (hF : Summable (Function.uncurry F)) :
    Summable fun p : ℕ × ℕ ↦ F (-(p.1 + 1 : ℤ)) (-(p.2 + 1 : ℤ)) :=
  hF.comp_injective (i := fun p : ℕ × ℕ ↦ (-(p.1 + 1 : ℤ), -(p.2 + 1 : ℤ))) fun _ _ h ↦
    Prod.ext (negSucc_inj (Prod.ext_iff.mp h).1) (negSucc_inj (Prod.ext_iff.mp h).2)

private lemma tsum_double_ofReal {F : ℤ → ℤ → ℂ} {G : ℤ → ℤ → ℝ}
    (h : (fun p : ℤ × ℤ ↦ F p.1 p.2) = fun p : ℤ × ℤ ↦ ((G p.1 p.2 : ℝ) : ℂ)) :
    (∑' n : ℤ, ∑' m : ℤ, F n m) = ((∑' n : ℤ, ∑' m : ℤ, G n m : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  exact tsum_congr fun n ↦ by rw [Complex.ofReal_tsum]; exact tsum_congr fun m ↦ congrFun h (n, m)

private lemma tsum_int_split {f : ℤ → ℝ} (hf : Summable f) :
    ∑' n : ℤ, f n = (∑' n : ℕ, f n) + ∑' m : ℕ, f (-(m + 1 : ℤ)) :=
  tsum_of_nat_of_neg_add_one (summable_int_nat hf) (summable_int_neg hf)

private lemma tsum_nat_add_le_geom {g : ℕ → ℝ} {C r : ℝ} (k : ℕ) (hg : Summable g)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hC : ∀ n : ℕ, g (n + k) ≤ C * r ^ n) :
    ∑' n : ℕ, g n ≤ (∑ i ∈ Finset.range k, g i) + C / (1 - r) := by
  rw [← hg.sum_add_tsum_nat_add k]; gcongr
  refine (((summable_nat_add_iff k).mpr hg).tsum_le_tsum hC
    ((summable_geometric_of_lt_one hr0 hr1).mul_left C)).trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]

private lemma ge_sub_geom_of_tsum_nat_neg {g : ℕ → ℝ} {C r : ℝ} (k : ℕ) (hg : Summable g)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hC : ∀ n : ℕ, -(C * r ^ n) ≤ g (n + k)) :
    (∑ i ∈ Finset.range k, g i) - C / (1 - r) ≤ ∑' n : ℕ, g n := by
  rw [← hg.sum_add_tsum_nat_add k, sub_eq_add_neg]; gcongr
  refine le_trans (le_of_eq ?_) (((summable_geometric_of_lt_one hr0 hr1).mul_left
    C).neg.tsum_le_tsum hC ((summable_nat_add_iff k).mpr hg))
  rw [tsum_neg, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]

private lemma tsum_nat_ge_sum_range_of_nonneg {g : ℕ → ℝ} (k : ℕ) (hg : Summable g)
    (h0 : ∀ n : ℕ, 0 ≤ g n) : ∑ i ∈ Finset.range k, g i ≤ ∑' n : ℕ, g n := by
  rw [← hg.sum_add_tsum_nat_add k]; exact le_add_of_nonneg_right (tsum_nonneg fun n ↦ h0 (n + k))

private lemma tsum_nat_le_sum_range_of_nonpos {g : ℕ → ℝ} (k : ℕ) (hg : Summable g)
    (h0 : ∀ n : ℕ, g n ≤ 0) : ∑' n : ℕ, g n ≤ ∑ i ∈ Finset.range k, g i := by
  rw [← hg.sum_add_tsum_nat_add k]; exact add_le_of_nonpos_right (tsum_nonpos fun n ↦ h0 (n + k))


private lemma one_div_zpow_neg (c : ℝ) (k : ℕ) : (1 / c : ℝ) ^ (-(k : ℤ)) = c ^ k := by
  rw [zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv]


private lemma tsum_prod_int_split {F : ℤ → ℤ → ℝ} (hF : Summable (Function.uncurry F)) :
    ∑' n : ℤ, ∑' m : ℤ, F n m =
      (∑' n : ℕ, ∑' m : ℕ, F n m) + (∑' n : ℕ, ∑' k : ℕ, F n (-(k + 1 : ℤ))) +
      (∑' j : ℕ, ∑' m : ℕ, F (-(j + 1 : ℤ)) m) +
      (∑' j : ℕ, ∑' k : ℕ, F (-(j + 1 : ℤ)) (-(k + 1 : ℤ))) := by
  have h1 : Summable fun p : ℤ × ℕ ↦ F p.1 p.2 :=
    hF.comp_injective (i := fun p : ℤ × ℕ ↦ (p.1, (p.2 : ℤ))) fun _ _ h ↦
      Prod.ext (Prod.ext_iff.mp h).1 (Int.natCast_inj.mp (Prod.ext_iff.mp h).2)
  have h2 : Summable fun p : ℤ × ℕ ↦ F p.1 (-(p.2 + 1 : ℤ)) :=
    hF.comp_injective (i := fun p : ℤ × ℕ ↦ (p.1, -(p.2 + 1 : ℤ))) fun _ _ h ↦
      Prod.ext (Prod.ext_iff.mp h).1 (negSucc_inj (Prod.ext_iff.mp h).2)
  have hrow1 := (h1.hasSum.prod_fiberwise fun n ↦ (h1.prod_factor n).hasSum).summable
  have hrow2 := (h2.hasSum.prod_fiberwise fun n ↦ (h2.prod_factor n).hasSum).summable
  rw [show (fun n : ℤ ↦ ∑' m : ℤ, F n m) =
      fun n : ℤ ↦ (∑' m : ℕ, F n m) + ∑' k : ℕ, F n (-(k + 1 : ℤ)) from
    funext fun n ↦ tsum_int_split (hF.prod_factor n), hrow1.tsum_add hrow2,
    tsum_int_split hrow1, tsum_int_split hrow2]; ring


/-! ### Section 7.3 Step 3 Kronecker counterexamples (`main.tex:914–927`) -/

private noncomputable def kronTau : ℂ := Complex.I * (Real.log 4 / (2 * Real.pi))
private noncomputable def kronY : ℂ := Complex.I * (Real.log 2 / 2)
private noncomputable def kronZ : ℂ := Complex.I * (Real.log 3 / 2)

private lemma im_I_mul_ofReal (r : ℝ) : (Complex.I * (r : ℂ)).im = r := by
  rw [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, Complex.ofReal_re]

private lemma kron_params :
    (0 < kronTau.im ∧ 0 < kronY.im ∧ kronY.im < Real.pi * kronTau.im ∧
      0 < kronZ.im ∧ kronZ.im < Real.pi * kronTau.im) ∧
      (jacobiTheta₁ kronY kronTau ≠ 0 ∧ jacobiTheta₁ kronZ kronTau ≠ 0) ∧
      (Complex.exp (2 * Real.pi * Complex.I * kronTau) = 1 / 4 ∧
        Complex.exp (2 * Complex.I * kronY) = 1 / 2 ∧
        Complex.exp (2 * Complex.I * kronZ) = 1 / 3) := by
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have htau : kronTau.im = Real.log 4 / (2 * Real.pi) := by
    simpa [kronTau] using im_I_mul_ofReal (Real.log 4 / (2 * Real.pi))
  have hy : kronY.im = Real.log 2 / 2 := by simpa [kronY] using im_I_mul_ofReal (Real.log 2 / 2)
  have hz : kronZ.im = Real.log 3 / 2 := by simpa [kronZ] using im_I_mul_ofReal (Real.log 3 / 2)
  have hpt : Real.pi * kronTau.im = Real.log 2 := by rw [htau, hl4]; field_simp [Real.pi_ne_zero]
  have hτ : 0 < kronTau.im := by
    rw [htau, hl4]; positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2), Real.pi_pos]
  have hy0 : 0 < kronY.im := by rw [hy]; exact div_pos (Real.log_pos (by norm_num)) zero_lt_two
  have hz0 : 0 < kronZ.im := by rw [hz]; exact div_pos (Real.log_pos (by norm_num)) zero_lt_two
  have hyτ : kronY.im < Real.pi * kronTau.im := by
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hzτ : kronZ.im < Real.pi * kronTau.im := by
    linarith [hl4, Real.log_lt_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < 4)]
  have hexp (r : ℝ) (hr : 0 < r) :
      Complex.exp (2 * Complex.I * (Complex.I * ((Real.log r : ℂ) / 2))) = ((r⁻¹ : ℝ) : ℂ) := by
    rw [show 2 * Complex.I * (Complex.I * ((Real.log r : ℂ) / 2)) = ((-Real.log r : ℝ) : ℂ) by
      push_cast; linear_combination (Real.log r : ℂ) * Complex.I_sq,
      ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hr]
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
  refine ⟨⟨hτ, hy0, hyτ, hz0, hzτ⟩,
    ⟨jacobiTheta₁_ne_zero_of_im_mem_Ioo hτ (by rwa [abs_of_pos hy0]) (by rwa [abs_of_pos hy0]),
     jacobiTheta₁_ne_zero_of_im_mem_Ioo hτ (by rwa [abs_of_pos hz0]) (by rwa [abs_of_pos hz0])⟩,
    ?_, by simpa [kronY] using hexp 2 (by norm_num), by simpa [kronZ] using hexp 3 (by norm_num)⟩
  rw [show 2 * Real.pi * Complex.I * kronTau = ((-Real.log 4 : ℝ) : ℂ) by
    dsimp only [kronTau]; push_cast
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * ((Real.log 4 : ℂ) / (2 * Real.pi))) =
      Complex.I ^ 2 * (2 * (Real.pi : ℂ) * ((Real.log 4 : ℂ) / (2 * Real.pi))) by ring,
      Complex.I_sq, mul_div_cancel₀ _ h2pi]; ring,
    ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

private lemma exp_two_mul_int_I (n : ℤ) (w : ℂ) :
    Complex.exp (2 * (n : ℂ) * Complex.I * w) = Complex.exp (2 * Complex.I * w) ^ n := by
  rw [show 2 * (n : ℂ) * Complex.I * w = (n : ℂ) * (2 * Complex.I * w) by ring, Complex.exp_int_mul]

private lemma summable_kron_real {c d : ℝ} (hc1 : 1 / 4 < c) (hc2 : c < 1) (hd : d ≠ 0) :
    Summable fun n : ℤ ↦ c ^ n / (1 - (1 / 4 : ℝ) ^ n * d) := by
  have hq : ‖((1 / 4 : ℝ) : ℂ)‖ = 1 / 4 := by norm_num
  have hz : ‖(c : ℂ)‖ = c := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  exact Complex.summable_ofReal.mp ((summable_kroneckerKernel (q := ((1 / 4 : ℝ) : ℂ))
    (z := (c : ℂ)) (a := (d : ℂ)) (by norm_num) (by linarith)
    (by linarith) (by exact_mod_cast hd)).congr fun n ↦ by push_cast; ring)

private lemma kron_nat_sum_le {r d : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hs : Summable fun n : ℕ ↦ r ^ (n : ℤ) / (1 - (1 / 4 : ℝ) ^ (n : ℤ) * d)) :
    (∑' n : ℕ, r ^ (n : ℤ) / (1 - (1 / 4 : ℝ) ^ (n : ℤ) * d)) ≤
      1 / (1 - d) + (r / (1 - d / 4)) / (1 - r) := by
  have hbound := tsum_nat_add_le_geom 1 hs hr0 hr1 (C := r / (1 - d / 4)) fun n ↦ by
    rw [zpow_natCast, zpow_natCast]
    have hpow : (1 / 4 : ℝ) ^ (n + 1) ≤ 1 / 4 :=
      pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero n)
    have hden : 1 - d / 4 ≤ 1 - (1 / 4 : ℝ) ^ (n + 1) * d := by nlinarith
    rw [div_le_iff₀ (by linarith), pow_succ',
      show r / (1 - d / 4) * r ^ n * (1 - (1 / 4 : ℝ) ^ (n + 1) * d) =
        r * r ^ n * ((1 - (1 / 4 : ℝ) ^ (n + 1) * d) / (1 - d / 4)) by ring]
    exact le_mul_of_one_le_right (mul_nonneg hr0 (pow_nonneg hr0 n))
      ((one_le_div (by linarith : 0 < 1 - d / 4)).mpr hden)
  simpa only [Finset.sum_range_one, Int.natCast_zero, zpow_zero, one_mul] using hbound

private lemma kron_neg_nonpos {r d : ℝ} (hr0 : 0 ≤ r) (hd : 1 / 4 < d) (m : ℕ) :
    r ^ (-(m + 1 : ℤ)) / (1 - (1 / 4 : ℝ) ^ (-(m + 1 : ℤ)) * d) ≤ 0 := by
  have hge : (4 : ℝ) ≤ (1 / 4 : ℝ) ^ (-(m + 1 : ℤ)) := by
    rw [show (-(m + 1 : ℤ)) = -((m + 1 : ℕ) : ℤ) by omega, one_div_zpow_neg]
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.succ_pos m)
  exact div_nonpos_of_nonneg_of_nonpos (zpow_nonneg hr0 _) (by nlinarith)

private lemma summable_div_one_add {f : ℤ → ℝ} {c : ℝ} (hf : Summable f) (hc : 0 ≤ c) :
    Summable fun n : ℤ ↦ f n / (1 + c * (1 / 4 : ℝ) ^ n) := by
  refine hf.norm.of_norm_bounded fun n ↦ ?_
  have h0 : 0 ≤ c * (1 / 4 : ℝ) ^ n := mul_nonneg hc (by positivity)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < 1 + c * _)]
  exact div_le_self (abs_nonneg _) (by linarith)

private noncomputable def kronReal (n : ℤ) : ℝ :=
  (1 / 2 : ℝ) ^ n / (1 - (1 / 4 : ℝ) ^ n * (1 / 3))

private lemma summable_kronReal : Summable kronReal :=
  summable_kron_real (by norm_num) (by norm_num) (by norm_num)

private lemma kronReal_sum_le : ∑' n : ℤ, kronReal n ≤ -3 := by
  rw [tsum_int_split summable_kronReal]
  have hnat := kron_nat_sum_le (r := 1 / 2) (d := 1 / 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (summable_int_nat summable_kronReal)
  have hneg := tsum_nat_le_sum_range_of_nonpos 1 (summable_int_neg summable_kronReal)
    fun m ↦ kron_neg_nonpos (by norm_num) (by norm_num) m
  have hm1 : kronReal (-1) = -6 := by dsimp only [kronReal]; norm_num
  rw [Finset.sum_range_one, show (-(↑(0 : ℕ) + 1 : ℤ)) = -1 from rfl, hm1] at hneg
  dsimp only [kronReal] at hneg ⊢; simp_rw [zpow_natCast]; norm_num at hnat; linarith

private lemma kron_rhs_base :
    Complex.I / 2 * kroneckerFunction kronY kronZ kronTau =
      ((∑' n : ℤ, kronReal n : ℝ) : ℂ) := by
  obtain ⟨⟨hτ, hy0, hyτ, _, _⟩, ⟨hy_ne, hz_ne⟩, ⟨hq_val, hy_val, hz_val⟩⟩ := kron_params
  rw [← kroneckerIdentity hτ hy0 hyτ hz_ne hy_ne, Complex.ofReal_tsum]
  exact tsum_congr fun n ↦ by
    dsimp only [kronReal]; rw [exp_two_mul_int_I, hq_val, hy_val, hz_val]; push_cast; rfl

private noncomputable def s1Real (n : ℤ) : ℝ := kronReal n / (1 + (1 / 4 : ℝ) ^ n)

private lemma summable_s1Real : Summable s1Real :=
  (summable_div_one_add summable_kronReal zero_le_one).congr fun _ ↦ by simp only [s1Real, one_mul]

private lemma s1Real_neg_tail_le (j : ℕ) :
    -(1 / 16 : ℝ) * (1 / 8) ^ j ≤ s1Real (-(j + 2 : ℤ)) := by
  dsimp only [s1Real, kronReal]
  rw [show (-(j + 2 : ℤ)) = -((j + 2 : ℕ) : ℤ) by omega, one_div_zpow_neg, one_div_zpow_neg]
  have h4j : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have h4 : (4 : ℝ) ^ (j + 2) = 16 * (4 : ℝ) ^ j := by rw [pow_add]; ring
  have h2 : (2 : ℝ) ^ (j + 2) = 4 * (2 : ℝ) ^ j := by rw [pow_add]; ring
  have hden1 : 4 * (4 : ℝ) ^ j ≤ (4 : ℝ) ^ (j + 2) * (1 / 3) - 1 := by rw [h4]; linarith
  have hden2 : 16 * (4 : ℝ) ^ j ≤ 1 + (4 : ℝ) ^ (j + 2) := by rw [h4]; linarith
  rw [show (2 : ℝ) ^ (j + 2) / (1 - (4 : ℝ) ^ (j + 2) * (1 / 3)) / (1 + (4 : ℝ) ^ (j + 2)) =
    -((2 : ℝ) ^ (j + 2) / (((4 : ℝ) ^ (j + 2) * (1 / 3) - 1) * (1 + (4 : ℝ) ^ (j + 2)))) by
    rw [← div_neg, div_div]; congr 1; ring, neg_mul, neg_le_neg_iff,
    div_le_iff₀ (mul_pos (by linarith) (by positivity)), h2]
  have hmul := mul_le_mul_of_nonneg_left (mul_le_mul hden1 hden2 (by positivity) (by linarith))
    (by positivity : 0 ≤ (1 / 16 : ℝ) * (1 / 8) ^ j)
  have hpow : (1 / 8 : ℝ) ^ j * (4 * (4 : ℝ) ^ j * (16 * (4 : ℝ) ^ j)) = 64 * (2 : ℝ) ^ j := by
    rw [show (1 / 8 : ℝ) ^ j * (4 * (4 : ℝ) ^ j * (16 * (4 : ℝ) ^ j)) =
      64 * ((1 / 8 : ℝ) ^ j * ((4 : ℝ) ^ j * (4 : ℝ) ^ j)) by ring, ← mul_pow, ← mul_pow]; norm_num
  rw [mul_assoc (1 / 16 : ℝ), hpow] at hmul; linarith

/-- Counterexample to the single-factor Kronecker extension (`main.tex:915–917`) at
$q = 1/4$ ($\tau = i \log 4 / (2\pi)$), $y = i \log 2 / 2$, $z = i \log 3 / 2$, $\alpha = -1$:
all Kronecker hypotheses hold and the bilateral sum is strictly positive, whereas the right-hand
side is strictly negative ($\le -12/5$). -/
theorem discrepancy_kronecker_step3_single :
    (let τ : ℂ := Complex.I * (Real.log 4 / (2 * Real.pi))
    let q : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ)
    let y : ℂ := Complex.I * (Real.log 2 / 2)
    let z : ℂ := Complex.I * (Real.log 3 / 2)
    let α : ℂ := -1
    0 < τ.im ∧ 0 < y.im ∧ y.im < Real.pi * τ.im ∧
      jacobiTheta₁ z τ ≠ 0 ∧ jacobiTheta₁ y τ ≠ 0 ∧ 1 - q * α ≠ 0 ∧
      Summable (fun n : ℤ ↦ Complex.exp (2 * (n : ℂ) * Complex.I * y) /
        ((1 - q ^ n * Complex.exp (2 * Complex.I * z)) * (1 - q ^ n * α))) ∧
      (∑' n : ℤ, Complex.exp (2 * (n : ℂ) * Complex.I * y) /
        ((1 - q ^ n * Complex.exp (2 * Complex.I * z)) * (1 - q ^ n * α))) ≠
        Complex.I / (2 * (1 - q * α)) * kroneckerFunction y z τ) := by
  intro τ q y z α
  obtain ⟨⟨hτ, hy0, hyτ, _, _⟩, ⟨hy_ne, hz_ne⟩, ⟨hq_val, hy_val, hz_val⟩⟩ := kron_params
  have hq : q = 1 / 4 := hq_val
  have hca : 1 - q * α ≠ 0 := by rw [hq]; norm_num [α]
  have hLHS_cast : (fun n : ℤ ↦ Complex.exp (2 * (n : ℂ) * Complex.I * y) /
      ((1 - q ^ n * Complex.exp (2 * Complex.I * z)) * (1 - q ^ n * α))) =
      fun n : ℤ ↦ ((s1Real n : ℝ) : ℂ) := by
    ext n; dsimp only [s1Real, kronReal, α]
    rw [exp_two_mul_int_I, hq, show y = kronY from rfl, show z = kronZ from rfl, hy_val, hz_val]
    push_cast; rw [← div_mul_eq_div_div]; congr 2; ring
  refine ⟨hτ, hy0, hyτ, hz_ne, hy_ne, hca,
    by rw [hLHS_cast]; exact Complex.ofRealCLM.summable summable_s1Real, ?_⟩
  have hRHS_real : Complex.I / (2 * (1 - q * α)) * kroneckerFunction y z τ =
      (((4 / 5 : ℝ) * ∑' n : ℤ, kronReal n : ℝ) : ℂ) := by
    rw [show Complex.I / (2 * (1 - q * α)) * kroneckerFunction y z τ =
        (1 / (1 - q * α)) * (Complex.I / 2 * kroneckerFunction kronY kronZ kronTau) by
        change _ = (1 / (1 - q * α)) * (Complex.I / 2 * kroneckerFunction y z τ); field_simp [hca],
      kron_rhs_base, show 1 / (1 - q * α) = ((4 / 5 : ℝ) : ℂ) by rw [hq]; norm_num [α],
      ← Complex.ofReal_mul]
  have hLHS_pos : 0 < ∑' n : ℤ, s1Real n := by
    rw [tsum_int_split summable_s1Real]
    have hnat_ge := tsum_nat_ge_sum_range_of_nonneg 3 (summable_int_nat summable_s1Real) fun n ↦ by
      dsimp only [s1Real, kronReal]
      have hpow : (1 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact div_nonneg (div_nonneg (by positivity) (by rw [zpow_natCast]; linarith)) (by positivity)
    have hneg_ge := ge_sub_geom_of_tsum_nat_neg 1 (summable_int_neg summable_s1Real)
      (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num : (1 / 8 : ℝ) < 1) (C := (1 / 16 : ℝ))
      fun j ↦ by
      simpa only [show -(↑(j + 1) + 1 : ℤ) = -(j + 2 : ℤ) by omega, neg_mul] using
        s1Real_neg_tail_le j
    have h012 : ∑ i ∈ Finset.range 3, s1Real i = 3 / 4 + 24 / 55 + 192 / 799 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        s1Real, kronReal]; norm_num
    have hm1 : s1Real (-1) = -6 / 5 := by dsimp only [s1Real, kronReal]; norm_num
    rw [h012] at hnat_ge
    rw [Finset.sum_range_one, show (-(↑(0 : ℕ) + 1 : ℤ)) = -1 from rfl, hm1] at hneg_ge
    linarith
  rw [hLHS_cast, ← Complex.ofReal_tsum, hRHS_real, ne_eq, Complex.ofReal_inj]
  linarith [kronReal_sum_le]

private noncomputable def s2Real (n : ℤ) : ℝ := s1Real n / (1 + 2 * (1 / 4 : ℝ) ^ n)

/-- Counterexample to the two-factor Kronecker extension (`main.tex:919–921`) at
$q = 1/4$, $y = i \log 2 / 2$, $z = i \log 3 / 2$, $\alpha = -1$, $\beta = -2$:
all hypotheses hold and the bilateral sum is strictly positive, whereas the right-hand side is
strictly negative ($\le -32/15$). -/
theorem discrepancy_kronecker_step3_double :
    (let τ : ℂ := Complex.I * (Real.log 4 / (2 * Real.pi))
    let q : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ)
    let y : ℂ := Complex.I * (Real.log 2 / 2)
    let z : ℂ := Complex.I * (Real.log 3 / 2)
    let α : ℂ := -1
    let β : ℂ := -2
    0 < τ.im ∧ 0 < y.im ∧ y.im < Real.pi * τ.im ∧
      jacobiTheta₁ z τ ≠ 0 ∧ jacobiTheta₁ y τ ≠ 0 ∧
      1 - q * α * Complex.exp (2 * Complex.I * y) ≠ 0 ∧
      1 - q * β * Complex.exp (2 * Complex.I * y) ≠ 0 ∧
      Summable (fun n : ℤ ↦ Complex.exp (2 * (n : ℂ) * Complex.I * y) /
        ((1 - q ^ n * Complex.exp (2 * Complex.I * z)) * (1 - q ^ n * α) * (1 - q ^ n * β))) ∧
      (∑' n : ℤ, Complex.exp (2 * (n : ℂ) * Complex.I * y) /
        ((1 - q ^ n * Complex.exp (2 * Complex.I * z)) * (1 - q ^ n * α) * (1 - q ^ n * β))) ≠
        Complex.I * kroneckerFunction y z τ /
          (2 * (1 - q * α * Complex.exp (2 * Complex.I * y)) *
            (1 - q * β * Complex.exp (2 * Complex.I * y)))) := by
  intro τ q y z α β
  obtain ⟨⟨hτ, hy0, hyτ, _, _⟩, ⟨hy_ne, hz_ne⟩, ⟨hq_val, hy_val, hz_val⟩⟩ := kron_params
  have hq : q = 1 / 4 := hq_val
  have hy : Complex.exp (2 * Complex.I * y) = 1 / 2 := hy_val
  have hca : 1 - q * α * Complex.exp (2 * Complex.I * y) ≠ 0 := by rw [hq, hy]; norm_num [α]
  have hcb : 1 - q * β * Complex.exp (2 * Complex.I * y) ≠ 0 := by rw [hq, hy]; norm_num [β]
  have hLHS_cast : (fun n : ℤ ↦ Complex.exp (2 * (n : ℂ) * Complex.I * y) /
      ((1 - q ^ n * Complex.exp (2 * Complex.I * z)) * (1 - q ^ n * α) * (1 - q ^ n * β))) =
      fun n : ℤ ↦ ((s2Real n : ℝ) : ℂ) := by
    ext n; dsimp only [s2Real, s1Real, kronReal, α, β]
    rw [exp_two_mul_int_I, hq, hy, show z = kronZ from rfl, hz_val]
    push_cast; rw [← div_mul_eq_div_div, ← div_mul_eq_div_div]; congr 1; ring
  have hs2_sum : Summable s2Real := summable_div_one_add summable_s1Real (by norm_num)
  refine ⟨hτ, hy0, hyτ, hz_ne, hy_ne, hca, hcb,
    by rw [hLHS_cast]; exact Complex.ofRealCLM.summable hs2_sum, ?_⟩
  have hRHS_real : Complex.I * kroneckerFunction y z τ /
      (2 * (1 - q * α * Complex.exp (2 * Complex.I * y)) *
        (1 - q * β * Complex.exp (2 * Complex.I * y))) =
      (((32 / 45 : ℝ) * ∑' n : ℤ, kronReal n : ℝ) : ℂ) := by
    rw [show Complex.I * kroneckerFunction y z τ /
        (2 * (1 - q * α * Complex.exp (2 * Complex.I * y)) *
          (1 - q * β * Complex.exp (2 * Complex.I * y))) =
        (1 / ((1 - q * α * Complex.exp (2 * Complex.I * y)) *
          (1 - q * β * Complex.exp (2 * Complex.I * y)))) *
        (Complex.I / 2 * kroneckerFunction kronY kronZ kronTau) by
        change _ = _ * (Complex.I / 2 * kroneckerFunction y z τ); field_simp [hca, hcb],
      kron_rhs_base, show 1 / ((1 - q * α * Complex.exp (2 * Complex.I * y)) *
        (1 - q * β * Complex.exp (2 * Complex.I * y))) = ((32 / 45 : ℝ) : ℂ) by
        rw [hq, hy]; norm_num [α, β], ← Complex.ofReal_mul]
  have hLHS_pos : 0 < ∑' n : ℤ, s2Real n := by
    rw [tsum_int_split hs2_sum]
    have hnat_ge := tsum_nat_ge_sum_range_of_nonneg 1 (summable_int_nat hs2_sum) fun n ↦ by
      dsimp only [s2Real, s1Real, kronReal]
      have hpow : (1 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact div_nonneg (div_nonneg (div_nonneg (by positivity) (by rw [zpow_natCast]; linarith))
        (by positivity)) (by positivity)
    have hneg_ge := ge_sub_geom_of_tsum_nat_neg 1 (summable_int_neg hs2_sum)
      (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num : (1 / 8 : ℝ) < 1) (C := (1 / 16 : ℝ))
      fun j ↦ by
      have hs1_le : s1Real (-(j + 2 : ℤ)) ≤ 0 := by
        dsimp only [s1Real]; exact div_nonpos_of_nonpos_of_nonneg
          (kron_neg_nonpos (by norm_num) (by norm_num) (j + 1)) (by positivity)
      have h0 : 0 ≤ (1 / 4 : ℝ) ^ (-(j + 2 : ℤ)) := by positivity
      have hs1_s2 : s1Real (-(j + 2 : ℤ)) ≤ s2Real (-(j + 2 : ℤ)) := by
        dsimp only [s2Real]; exact (le_div_iff₀ (by linarith)).mpr (by nlinarith)
      simpa only [show -(↑(j + 1) + 1 : ℤ) = -(j + 2 : ℤ) by omega, neg_mul] using
        (s1Real_neg_tail_le j).trans hs1_s2
    have h0_val : s2Real 0 = 1 / 4 := by simp only [s2Real, s1Real, kronReal]; norm_num
    have hm1_val : s2Real (-1) = -2 / 15 := by simp only [s2Real, s1Real, kronReal]; norm_num
    rw [Finset.sum_range_one, Nat.cast_zero, h0_val] at hnat_ge
    rw [Finset.sum_range_one, show (-(↑(0 : ℕ) + 1 : ℤ)) = -1 from rfl, hm1_val] at hneg_ge
    linarith
  rw [hLHS_cast, ← Complex.ofReal_tsum, hRHS_real, ne_eq, Complex.ofReal_inj]
  linarith [kronReal_sum_le]

private noncomputable def aRog (n : ℤ) : ℝ := (1 / 2 : ℝ) ^ n / (1 - (1 / 4 : ℝ) ^ n * (1 / 2))
private noncomputable def bRog (m : ℤ) : ℝ := (1 / 3 : ℝ) ^ m / (1 - (1 / 4 : ℝ) ^ m * (1 / 3))
private noncomputable def rogReal (n m : ℤ) : ℝ := aRog n * bRog m / (1 + (1 / 4 : ℝ) ^ (n + m))

private lemma rogReal_neg_neg_le (j k : ℕ) :
    rogReal (-(j + 1 : ℤ)) (-(k + 1 : ℤ)) ≤ (9 / 8 : ℝ) * (1 / 8) ^ j * (3 / 16) ^ k := by
  dsimp only [rogReal, aRog, bRog]
  rw [show (-(j + 1 : ℤ)) = -((j + 1 : ℕ) : ℤ) by omega,
    show (-(k + 1 : ℤ)) = -((k + 1 : ℕ) : ℤ) by omega,
    show -((j + 1 : ℕ) : ℤ) + -((k + 1 : ℕ) : ℤ) = -((j + k + 2 : ℕ) : ℤ) by omega]
  simp only [one_div_zpow_neg]
  have h4j : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have h4k : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have ha_abs : -((2 : ℝ) ^ (j + 1) / (1 - (4 : ℝ) ^ (j + 1) * (1 / 2))) ≤ 2 * (1 / 2 : ℝ) ^ j := by
    rw [← div_neg, neg_sub]
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by rw [pow_succ']; linarith : (4 : ℝ) ^ j ≤ (4 : ℝ) ^ (j + 1) * (1 / 2) - 1)).trans_eq ?_
    rw [pow_succ', show (1 / 2 : ℝ) ^ j = (2 : ℝ) ^ j / (4 : ℝ) ^ j by
      rw [← div_pow]; congr 1; norm_num]
    field_simp [(by positivity : (4 : ℝ) ^ j ≠ 0)]
  have hb_abs : -((3 : ℝ) ^ (k + 1) / (1 - (4 : ℝ) ^ (k + 1) * (1 / 3))) ≤ 9 * (3 / 4 : ℝ) ^ k := by
    rw [← div_neg, neg_sub]
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) (by rw [pow_succ']; linarith :
      (1 / 3 : ℝ) * (4 : ℝ) ^ k ≤ (4 : ℝ) ^ (k + 1) * (1 / 3) - 1)).trans_eq ?_
    rw [pow_succ', show (3 / 4 : ℝ) ^ k = (3 : ℝ) ^ k / (4 : ℝ) ^ k by rw [div_pow]]
    field_simp [(by positivity : (4 : ℝ) ^ k ≠ 0)]; ring
  have hb_nn : 0 ≤ -((3 : ℝ) ^ (k + 1) / (1 - (4 : ℝ) ^ (k + 1) * (1 / 3))) := by
    rw [← div_neg, neg_sub]; exact div_nonneg (by positivity) (by rw [pow_succ']; linarith)
  have hden_ge : 16 * (4 : ℝ) ^ j * (4 : ℝ) ^ k ≤ 1 + (4 : ℝ) ^ (j + k + 2) := by
    rw [pow_add, pow_add]; norm_num; linarith
  have hnum := mul_le_mul ha_abs hb_abs hb_nn (by positivity); rw [neg_mul_neg] at hnum
  refine (div_le_div_of_nonneg_right hnum (by positivity)).trans
    ((div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge).trans_eq ?_)
  rw [show (1 / 8 : ℝ) ^ j = (1 / 2 : ℝ) ^ j / (4 : ℝ) ^ j by rw [← div_pow]; congr 1; norm_num,
    show (3 / 16 : ℝ) ^ k = (3 / 4 : ℝ) ^ k / (4 : ℝ) ^ k by rw [← div_pow]; congr 1; norm_num]
  field_simp [(by positivity : (4 : ℝ) ^ j ≠ 0), (by positivity : (4 : ℝ) ^ k ≠ 0)]; ring

/-- Counterexample to the Rogers-type Kronecker extension (`main.tex:923–926`) at
$q = 1/4$ ($\tau = i \log 4 / (2\pi)$), $y_r = z_r = i \log 2 / 2$,
$x_r = w_r = i \log 3 / 2$, $\alpha = -1$:
all Kronecker hypotheses hold and the double sum converges to a strictly negative real number
($\le -261/14105$), whereas $z_r + y_r = \pi \tau$ forces $\theta_1(z_r + y_r \mid \tau) = 0$
and hence the right-hand side vanishes. -/
theorem discrepancy_kronecker_step3_rogers :
    (let τ : ℂ := Complex.I * (Real.log 4 / (2 * Real.pi))
    let q : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ)
    let y_r : ℂ := Complex.I * (Real.log 2 / 2)
    let z_r : ℂ := Complex.I * (Real.log 2 / 2)
    let x_r : ℂ := Complex.I * (Real.log 3 / 2)
    let w_r : ℂ := Complex.I * (Real.log 3 / 2)
    let α : ℂ := -1
    0 < τ.im ∧ 0 < y_r.im ∧ y_r.im < Real.pi * τ.im ∧ 0 < w_r.im ∧ w_r.im < Real.pi * τ.im ∧
      jacobiTheta₁ y_r τ ≠ 0 ∧ jacobiTheta₁ z_r τ ≠ 0 ∧
      jacobiTheta₁ x_r τ ≠ 0 ∧ jacobiTheta₁ w_r τ ≠ 0 ∧
      1 - q ^ 2 * α * Complex.exp (2 * Complex.I * (z_r + w_r)) ≠ 0 ∧
      Summable (Function.uncurry fun n m : ℤ ↦
        Complex.exp (2 * Complex.I * ((n : ℂ) * z_r + (m : ℂ) * w_r)) /
          ((1 - q ^ n * Complex.exp (2 * Complex.I * z_r)) *
            (1 - q ^ m * Complex.exp (2 * Complex.I * x_r)) * (1 - q ^ (n + m) * α))) ∧
      (∑' n : ℤ, ∑' m : ℤ,
        Complex.exp (2 * Complex.I * ((n : ℂ) * z_r + (m : ℂ) * w_r)) /
          ((1 - q ^ n * Complex.exp (2 * Complex.I * z_r)) *
            (1 - q ^ m * Complex.exp (2 * Complex.I * x_r)) * (1 - q ^ (n + m) * α))) ≠
        -(kroneckerFunction y_r z_r τ * kroneckerFunction x_r w_r τ) /
          (4 * (1 - q ^ 2 * α * Complex.exp (2 * Complex.I * (z_r + w_r))))) := by
  intro τ q y_r z_r x_r w_r α
  obtain ⟨⟨hτ, hy0, hyτ, hw0, hwτ⟩, ⟨hy_ne, hx_ne⟩, ⟨hq_val, hy_val, hx_val⟩⟩ := kron_params
  have hq : q = 1 / 4 := hq_val
  have ha_sum : Summable aRog := summable_kron_real (by norm_num) (by norm_num) (by norm_num)
  have hb_sum : Summable bRog := summable_kron_real (by norm_num) (by norm_num) (by norm_num)
  have hrog_sum : Summable (Function.uncurry rogReal) := by
    refine (summable_prod_mul ha_sum hb_sum).norm.of_norm_bounded fun ⟨n, m⟩ ↦ ?_
    have h0 : 0 ≤ (1 / 4 : ℝ) ^ (n + m) := by positivity
    rw [Function.uncurry_apply_pair]; dsimp only [rogReal]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
      abs_of_pos (by linarith : 0 < 1 + (1 / 4 : ℝ) ^ (n + m))]
    exact div_le_self (abs_nonneg _) (by linarith)
  have hLHS_cast : (fun p : ℤ × ℤ ↦
      Complex.exp (2 * Complex.I * ((p.1 : ℂ) * z_r + (p.2 : ℂ) * w_r)) /
        ((1 - q ^ p.1 * Complex.exp (2 * Complex.I * z_r)) *
          (1 - q ^ p.2 * Complex.exp (2 * Complex.I * x_r)) * (1 - q ^ (p.1 + p.2) * α))) =
      fun p : ℤ × ℤ ↦ ((rogReal p.1 p.2 : ℝ) : ℂ) := by
    ext ⟨n, m⟩; dsimp only [rogReal, aRog, bRog, α]
    rw [show 2 * Complex.I * ((n : ℂ) * z_r + (m : ℂ) * w_r) =
        2 * (n : ℂ) * Complex.I * kronY + 2 * (m : ℂ) * Complex.I * kronZ by
        dsimp only [z_r, w_r, kronY, kronZ]; ring, Complex.exp_add, exp_two_mul_int_I,
      exp_two_mul_int_I, hq, show z_r = kronY from rfl, show x_r = kronZ from rfl, hy_val, hx_val]
    push_cast; rw [div_mul_div_comm, div_div]; congr 1; ring
  have h1_ne : 1 - q ^ 2 * α * Complex.exp (2 * Complex.I * (z_r + w_r)) ≠ 0 := by
    rw [show 2 * Complex.I * (z_r + w_r) = 2 * Complex.I * kronY + 2 * Complex.I * kronZ by
      dsimp only [z_r, w_r, kronY, kronZ]; ring, Complex.exp_add, hq, hy_val, hx_val]
    norm_num [α]
  refine ⟨hτ, hy0, hyτ, hw0, hwτ, hy_ne, hy_ne, hx_ne, hx_ne, h1_ne,
    by rw [show (Function.uncurry _) = _ from hLHS_cast]
       exact Complex.ofRealCLM.summable hrog_sum, ?_⟩
  have hRHS_zero : -(kroneckerFunction y_r z_r τ * kroneckerFunction x_r w_r τ) /
      (4 * (1 - q ^ 2 * α * Complex.exp (2 * Complex.I * (z_r + w_r)))) = ((0 : ℝ) : ℂ) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hzy : z_r + y_r = 0 + (Real.pi : ℂ) * τ := by
      dsimp only [z_r, y_r, τ]
      rw [show Real.log 4 = 2 * Real.log 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num]
      push_cast; field_simp [hpi]; ring
    have htheta_zero : jacobiTheta₁ (z_r + y_r) τ = 0 := by
      rw [hzy, show τ = kronTau from rfl, jacobiTheta₁_add_pi_mul_tau hτ 0, jacobiTheta₁_zero]
      simp
    rw [kroneckerFunction_eq_zero_of_theta_add_eq_zero htheta_zero]
    simp
  have hLHS_neg : ∑' n : ℤ, ∑' m : ℤ, rogReal n m < 0 := by
    rw [tsum_prod_int_split hrog_sum]
    have ha_nat := summable_int_nat ha_sum; have hb_nat := summable_int_nat hb_sum
    have ha0 (n : ℕ) : 0 ≤ aRog n := by
      dsimp only [aRog]; have hpow : (1 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact div_nonneg (by positivity) (by rw [zpow_natCast]; linarith)
    have hb0 (m : ℕ) : 0 ≤ bRog m := by
      dsimp only [bRog]; have hpow : (1 / 4 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact div_nonneg (by positivity) (by rw [zpow_natCast]; linarith)
    have hQpp : ∑' n : ℕ, ∑' m : ℕ, rogReal n m ≤ 45 / 7 := by
      have hf_pp := summable_nn hrog_sum; have hab_nat := ha_nat.mul_of_nonneg hb_nat ha0 hb0
      have hts := hf_pp.tsum_le_tsum (fun ⟨n, m⟩ ↦ by
        dsimp only [rogReal]; have h0 : 0 ≤ (1 / 4 : ℝ) ^ ((n : ℤ) + (m : ℤ)) := by positivity
        exact div_le_self (mul_nonneg (ha0 n) (hb0 m)) (by linarith)) hab_nat
      rw [← ha_nat.tsum_mul_tsum hb_nat hab_nat, hf_pp.tsum_prod] at hts
      have ha_le := kron_nat_sum_le (r := 1 / 2) (d := 1 / 2) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) ha_nat
      have hb_le := kron_nat_sum_le (r := 1 / 3) (d := 1 / 3) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hb_nat
      dsimp only [aRog, bRog] at ha_le hb_le hts; norm_num at ha_le hb_le
      exact hts.trans
        ((mul_le_mul ha_le hb_le (tsum_nonneg hb0) (by norm_num)).trans_eq (by norm_num))
    have hQpn : ∑' n : ℕ, ∑' k : ℕ, rogReal n (-(k + 1 : ℤ)) ≤ -8712 / 1085 := by
      have hf_pn := summable_pn hrog_sum
      have houter : Summable fun n : ℕ ↦ ∑' k : ℕ, rogReal n (-(k + 1 : ℤ)) :=
        (hf_pn.hasSum.prod_fiberwise fun n ↦ (hf_pn.prod_factor n).hasSum).summable
      have hneg (n k : ℕ) : rogReal n (-(k + 1 : ℤ)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (ha0 n) (kron_neg_nonpos (by norm_num) (by norm_num) k))
        (by positivity)
      have h1 := (tsum_nat_le_sum_range_of_nonpos 3 houter fun n ↦ tsum_nonpos (hneg n)).trans
        (Finset.sum_le_sum fun n _ ↦ by
          simpa only [Finset.sum_range_one, Nat.cast_zero, zero_add] using
            tsum_nat_le_sum_range_of_nonpos 1 (g := fun k : ℕ ↦ rogReal n (-(k + 1 : ℤ)))
              (hf_pn.prod_factor n) (hneg n))
      exact h1.trans_eq (by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          rogReal, aRog, bRog]; norm_num)
    have hQnp : ∑' j : ℕ, ∑' m : ℕ, rogReal (-(j + 1 : ℤ)) m ≤ 0 :=
      tsum_nonpos fun j ↦ tsum_nonpos fun m ↦ div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (kron_neg_nonpos (by norm_num) (by norm_num) j) (hb0 m))
        (by positivity)
    have hQmm : ∑' j : ℕ, ∑' k : ℕ, rogReal (-(j + 1 : ℤ)) (-(k + 1 : ℤ)) ≤ 144 / 91 := by
      have hg1 := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8)
        (by norm_num)).mul_left (9 / 8 : ℝ)
      have hg2 := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 16) (by norm_num)
      have hg_mm := hg1.mul_of_nonneg hg2 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
      have hf_mm := summable_mm hrog_sum
      have hts := hf_mm.tsum_le_tsum (fun ⟨j, k⟩ ↦ rogReal_neg_neg_le j k) hg_mm
      rw [← hg1.tsum_mul_tsum hg2 hg_mm, tsum_mul_left,
        tsum_geometric_of_lt_one (by norm_num) (by norm_num),
        tsum_geometric_of_lt_one (by norm_num) (by norm_num), hf_mm.tsum_prod] at hts
      exact hts.trans_eq (by norm_num)
    linarith
  rw [tsum_double_ofReal hLHS_cast, hRHS_zero, ne_eq, Complex.ofReal_inj]; exact hLHS_neg.ne

/-! ### Open-unit-disk Section 7.3 Step 3 Kronecker counterexamples (`main.tex:914–927`) -/

private lemma one_sub_quarter_zpow_mul_ne_zero {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    (hd4 : 1 < 4 * d) (n : ℤ) : (1 : ℂ) - (1 / 4 : ℂ) ^ n * (d : ℂ) ≠ 0 := by
  have hreal : (1 : ℝ) - (1 / 4 : ℝ) ^ n * d ≠ 0 := by
    rcases le_or_gt 0 n with hn | hn
    · lift n to ℕ using hn
      have hpow : (1 / 4 : ℝ) ^ (n : ℤ) ≤ 1 := by
        rw [zpow_natCast]; exact pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k + 1 : ℕ) : ℤ) := ⟨(-n - 1).toNat, by omega⟩
      rw [one_div_zpow_neg]
      have hpow : (4 : ℝ) ≤ (4 : ℝ) ^ (k + 1) := by
        calc (4 : ℝ) = (4 : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (4 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
  rw [show (1 : ℂ) - (1 / 4 : ℂ) ^ n * (d : ℂ) =
      (((1 : ℝ) - (1 / 4 : ℝ) ^ n * d : ℝ) : ℂ) by push_cast; rfl]
  exact Complex.ofReal_ne_zero.mpr hreal

private lemma one_add_pos_mul_quarter_zpow_ne_zero {c : ℝ} (hc : 0 ≤ c) (n : ℤ) :
    (1 : ℂ) + (c : ℂ) * (1 / 4 : ℂ) ^ n ≠ 0 := by
  have hpos : (0 : ℝ) < 1 + c * (1 / 4 : ℝ) ^ n := by positivity
  rw [show (1 : ℂ) + (c : ℂ) * (1 / 4 : ℂ) ^ n =
      (((1 : ℝ) + c * (1 / 4 : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl]
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

private noncomputable def s1UnitReal (n : ℤ) : ℝ :=
  kronReal n / (1 + (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n)

private lemma summable_s1UnitReal : Summable s1UnitReal :=
  summable_div_one_add summable_kronReal (by norm_num)

private lemma s1UnitReal_neg_tail_le (j : ℕ) :
    -(1 / 8 : ℝ) * (1 / 8) ^ j ≤ s1UnitReal (-(j + 2 : ℤ)) := by
  have hk : kronReal (-(j + 2 : ℤ)) ≤ 0 := by
    dsimp only [kronReal]
    exact kron_neg_nonpos (r := 1 / 2) (d := 1 / 3) (by norm_num) (by norm_num) (j + 1)
  have h1 : 0 < 1 + (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (-(j + 2 : ℤ)) := by positivity
  have hden : 1 + (1 / 4 : ℝ) ^ (-(j + 2 : ℤ)) ≤
      2 * (1 + (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (-(j + 2 : ℤ))) := by linarith
  have hs : 2 * s1Real (-(j + 2 : ℤ)) ≤ s1UnitReal (-(j + 2 : ℤ)) := by
    dsimp only [s1UnitReal, s1Real]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) h1]
    nlinarith
  linarith [s1Real_neg_tail_le j]

/-- Open-unit-disk counterexample to the single-factor Kronecker extension (`main.tex:915–917`) at
$q = 1/4$ ($\tau = i \log 4 / (2\pi)$), $y = i \log 2 / 2$, $z = i \log 3 / 2$, and
$\alpha = -1/2$ ($0 < \lvert\alpha\rvert < 1$): all Kronecker hypotheses and nonvanishing
denominators hold and the bilateral sum is at least $-8/7$, whereas the right-hand side is at most
$-8/3$. -/
theorem discrepancy_kronecker_step3_single_unit_disk :
    (let τ : ℂ := Complex.I * (Real.log 4 / (2 * Real.pi))
    let q : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ)
    let y : ℂ := Complex.I * (Real.log 2 / 2)
    let z : ℂ := Complex.I * (Real.log 3 / 2)
    let α : ℂ := -1 / 2
    0 < τ.im ∧ 0 < y.im ∧ y.im < Real.pi * τ.im ∧ 0 < z.im ∧ z.im < Real.pi * τ.im ∧
      α ≠ 0 ∧ ‖α‖ < 1 ∧ jacobiTheta₁ z τ ≠ 0 ∧ jacobiTheta₁ y τ ≠ 0 ∧ 1 - q * α ≠ 0 ∧
      (∀ n : ℤ, 1 - q ^ n * Complex.exp (2 * Complex.I * z) ≠ 0) ∧
      (∀ n : ℤ, 1 - q ^ n * α ≠ 0) ∧
      Summable (fun n : ℤ ↦ Complex.exp (2 * (n : ℂ) * Complex.I * y) /
        ((1 - q ^ n * Complex.exp (2 * Complex.I * z)) * (1 - q ^ n * α))) ∧
      (∑' n : ℤ, Complex.exp (2 * (n : ℂ) * Complex.I * y) /
        ((1 - q ^ n * Complex.exp (2 * Complex.I * z)) * (1 - q ^ n * α))) ≠
        Complex.I / (2 * (1 - q * α)) * kroneckerFunction y z τ) := by
  intro τ q y z α
  obtain ⟨⟨hτ, hy0, hyτ, hz0, hzτ⟩, ⟨hy_ne, hz_ne⟩, ⟨hq_val, hy_val, hz_val⟩⟩ := kron_params
  have hq : q = 1 / 4 := hq_val
  have hca : 1 - q * α ≠ 0 := by rw [hq]; norm_num [α]
  have hdz : ∀ n : ℤ, 1 - q ^ n * Complex.exp (2 * Complex.I * z) ≠ 0 := fun n ↦ by
    rw [hq, show z = kronZ from rfl, hz_val]
    simpa using one_sub_quarter_zpow_mul_ne_zero (d := 1 / 3) (by norm_num) (by norm_num)
      (by norm_num) n
  have hda : ∀ n : ℤ, 1 - q ^ n * α ≠ 0 := fun n ↦ by
    rw [hq, show α = -((1 / 2 : ℝ) : ℂ) by norm_num [α]]
    simpa [sub_eq_add_neg, mul_neg, mul_comm] using
      one_add_pos_mul_quarter_zpow_ne_zero (c := 1 / 2) (by norm_num) n
  have hLHS_cast : (fun n : ℤ ↦ Complex.exp (2 * (n : ℂ) * Complex.I * y) /
      ((1 - q ^ n * Complex.exp (2 * Complex.I * z)) * (1 - q ^ n * α))) =
      fun n : ℤ ↦ ((s1UnitReal n : ℝ) : ℂ) := by
    ext n; dsimp only [s1UnitReal, kronReal, α]
    rw [exp_two_mul_int_I, hq, show y = kronY from rfl, show z = kronZ from rfl, hy_val, hz_val]
    push_cast; rw [← div_mul_eq_div_div]; congr 2; ring
  refine ⟨hτ, hy0, hyτ, hz0, hzτ, by norm_num [α], by norm_num [α], hz_ne, hy_ne, hca, hdz, hda,
    by rw [hLHS_cast]; exact Complex.ofRealCLM.summable summable_s1UnitReal, ?_⟩
  have hRHS_real : Complex.I / (2 * (1 - q * α)) * kroneckerFunction y z τ =
      (((8 / 9 : ℝ) * ∑' n : ℤ, kronReal n : ℝ) : ℂ) := by
    rw [show Complex.I / (2 * (1 - q * α)) * kroneckerFunction y z τ =
        (1 / (1 - q * α)) * (Complex.I / 2 * kroneckerFunction kronY kronZ kronTau) by
        change _ = (1 / (1 - q * α)) * (Complex.I / 2 * kroneckerFunction y z τ); field_simp [hca],
      kron_rhs_base, show 1 / (1 - q * α) = ((8 / 9 : ℝ) : ℂ) by rw [hq]; norm_num [α],
      ← Complex.ofReal_mul]
  have hLHS_ge : (-8 / 7 : ℝ) ≤ ∑' n : ℤ, s1UnitReal n := by
    rw [tsum_int_split summable_s1UnitReal]
    have hnat_ge := tsum_nat_ge_sum_range_of_nonneg 1 (summable_int_nat summable_s1UnitReal)
      fun n ↦ by
      dsimp only [s1UnitReal, kronReal]
      have hpow : (1 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact div_nonneg (div_nonneg (by positivity) (by rw [zpow_natCast]; linarith)) (by positivity)
    have hneg_ge := ge_sub_geom_of_tsum_nat_neg 1 (summable_int_neg summable_s1UnitReal)
      (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num : (1 / 8 : ℝ) < 1) (C := (1 / 8 : ℝ))
      fun j ↦ by
      simpa only [show -(↑(j + 1) + 1 : ℤ) = -(j + 2 : ℤ) by omega, neg_mul] using
        s1UnitReal_neg_tail_le j
    have h0_val : s1UnitReal 0 = 1 := by dsimp only [s1UnitReal, kronReal]; norm_num
    have hm1_val : s1UnitReal (-1) = -2 := by dsimp only [s1UnitReal, kronReal]; norm_num
    rw [Finset.sum_range_one, Nat.cast_zero, h0_val] at hnat_ge
    rw [Finset.sum_range_one, show (-(↑(0 : ℕ) + 1 : ℤ)) = -1 from rfl, hm1_val] at hneg_ge
    linarith
  rw [hLHS_cast, ← Complex.ofReal_tsum, hRHS_real, ne_eq, Complex.ofReal_inj]
  linarith [kronReal_sum_le]

private noncomputable def s2UnitReal (n : ℤ) : ℝ :=
  s1UnitReal n / (1 + (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ n)

/-- Open-unit-disk counterexample to the two-factor Kronecker extension (`main.tex:919–921`) at
$q = 1/4$, $y = i \log 2 / 2$, $z = i \log 3 / 2$, $\alpha = -1/2$, $\beta = -1/3$
($0 < \lvert\alpha\rvert, \lvert\beta\rvert < 1$): all Kronecker hypotheses and nonvanishing
denominators hold and the bilateral sum is at least $-1/4$, whereas the right-hand side is at most
$-1152/425$. -/
theorem discrepancy_kronecker_step3_double_unit_disk :
    (let τ : ℂ := Complex.I * (Real.log 4 / (2 * Real.pi))
    let q : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ)
    let y : ℂ := Complex.I * (Real.log 2 / 2)
    let z : ℂ := Complex.I * (Real.log 3 / 2)
    let α : ℂ := -1 / 2
    let β : ℂ := -1 / 3
    0 < τ.im ∧ 0 < y.im ∧ y.im < Real.pi * τ.im ∧ 0 < z.im ∧ z.im < Real.pi * τ.im ∧
      α ≠ 0 ∧ β ≠ 0 ∧ α ≠ β ∧ ‖α‖ < 1 ∧ ‖β‖ < 1 ∧
      jacobiTheta₁ z τ ≠ 0 ∧ jacobiTheta₁ y τ ≠ 0 ∧
      1 - q * α * Complex.exp (2 * Complex.I * y) ≠ 0 ∧
      1 - q * β * Complex.exp (2 * Complex.I * y) ≠ 0 ∧
      (∀ n : ℤ, 1 - q ^ n * Complex.exp (2 * Complex.I * z) ≠ 0) ∧
      (∀ n : ℤ, 1 - q ^ n * α ≠ 0) ∧ (∀ n : ℤ, 1 - q ^ n * β ≠ 0) ∧
      Summable (fun n : ℤ ↦ Complex.exp (2 * (n : ℂ) * Complex.I * y) /
        ((1 - q ^ n * Complex.exp (2 * Complex.I * z)) * (1 - q ^ n * α) * (1 - q ^ n * β))) ∧
      (∑' n : ℤ, Complex.exp (2 * (n : ℂ) * Complex.I * y) /
        ((1 - q ^ n * Complex.exp (2 * Complex.I * z)) * (1 - q ^ n * α) * (1 - q ^ n * β))) ≠
        Complex.I * kroneckerFunction y z τ /
          (2 * (1 - q * α * Complex.exp (2 * Complex.I * y)) *
            (1 - q * β * Complex.exp (2 * Complex.I * y)))) := by
  intro τ q y z α β
  obtain ⟨⟨hτ, hy0, hyτ, hz0, hzτ⟩, ⟨hy_ne, hz_ne⟩, ⟨hq_val, hy_val, hz_val⟩⟩ := kron_params
  have hq : q = 1 / 4 := hq_val
  have hy : Complex.exp (2 * Complex.I * y) = 1 / 2 := hy_val
  have hca : 1 - q * α * Complex.exp (2 * Complex.I * y) ≠ 0 := by rw [hq, hy]; norm_num [α]
  have hcb : 1 - q * β * Complex.exp (2 * Complex.I * y) ≠ 0 := by rw [hq, hy]; norm_num [β]
  have hdz : ∀ n : ℤ, 1 - q ^ n * Complex.exp (2 * Complex.I * z) ≠ 0 := fun n ↦ by
    rw [hq, show z = kronZ from rfl, hz_val]
    simpa using one_sub_quarter_zpow_mul_ne_zero (d := 1 / 3) (by norm_num) (by norm_num)
      (by norm_num) n
  have hda : ∀ n : ℤ, 1 - q ^ n * α ≠ 0 := fun n ↦ by
    rw [hq, show α = -((1 / 2 : ℝ) : ℂ) by norm_num [α]]
    simpa [sub_eq_add_neg, mul_neg, mul_comm] using
      one_add_pos_mul_quarter_zpow_ne_zero (c := 1 / 2) (by norm_num) n
  have hdb : ∀ n : ℤ, 1 - q ^ n * β ≠ 0 := fun n ↦ by
    rw [hq, show β = -((1 / 3 : ℝ) : ℂ) by norm_num [β]]
    simpa [sub_eq_add_neg, mul_neg, mul_comm] using
      one_add_pos_mul_quarter_zpow_ne_zero (c := 1 / 3) (by norm_num) n
  have hLHS_cast : (fun n : ℤ ↦ Complex.exp (2 * (n : ℂ) * Complex.I * y) /
      ((1 - q ^ n * Complex.exp (2 * Complex.I * z)) * (1 - q ^ n * α) * (1 - q ^ n * β))) =
      fun n : ℤ ↦ ((s2UnitReal n : ℝ) : ℂ) := by
    ext n; dsimp only [s2UnitReal, s1UnitReal, kronReal, α, β]
    rw [exp_two_mul_int_I, hq, hy, show z = kronZ from rfl, hz_val]
    push_cast; rw [← div_mul_eq_div_div, ← div_mul_eq_div_div]; congr 1; ring
  have hs2_sum : Summable s2UnitReal := summable_div_one_add summable_s1UnitReal (by norm_num)
  refine ⟨hτ, hy0, hyτ, hz0, hzτ, by norm_num [α], by norm_num [β], by norm_num [α, β],
    by norm_num [α], by norm_num [β], hz_ne, hy_ne, hca, hcb, hdz, hda, hdb,
    by rw [hLHS_cast]; exact Complex.ofRealCLM.summable hs2_sum, ?_⟩
  have hRHS_real : Complex.I * kroneckerFunction y z τ /
      (2 * (1 - q * α * Complex.exp (2 * Complex.I * y)) *
        (1 - q * β * Complex.exp (2 * Complex.I * y))) =
      (((384 / 425 : ℝ) * ∑' n : ℤ, kronReal n : ℝ) : ℂ) := by
    rw [show Complex.I * kroneckerFunction y z τ /
        (2 * (1 - q * α * Complex.exp (2 * Complex.I * y)) *
          (1 - q * β * Complex.exp (2 * Complex.I * y))) =
        (1 / ((1 - q * α * Complex.exp (2 * Complex.I * y)) *
          (1 - q * β * Complex.exp (2 * Complex.I * y)))) *
        (Complex.I / 2 * kroneckerFunction kronY kronZ kronTau) by
        change _ = _ * (Complex.I / 2 * kroneckerFunction y z τ); field_simp [hca, hcb],
      kron_rhs_base, show 1 / ((1 - q * α * Complex.exp (2 * Complex.I * y)) *
        (1 - q * β * Complex.exp (2 * Complex.I * y))) = ((384 / 425 : ℝ) : ℂ) by
        rw [hq, hy]; norm_num [α, β], ← Complex.ofReal_mul]
  have hLHS_ge : (-1 / 4 : ℝ) ≤ ∑' n : ℤ, s2UnitReal n := by
    rw [tsum_int_split hs2_sum]
    have hnat_ge := tsum_nat_ge_sum_range_of_nonneg 1 (summable_int_nat hs2_sum) fun n ↦ by
      dsimp only [s2UnitReal, s1UnitReal, kronReal]
      have hpow : (1 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact div_nonneg (div_nonneg (div_nonneg (by positivity) (by rw [zpow_natCast]; linarith))
        (by positivity)) (by positivity)
    have hneg_ge := ge_sub_geom_of_tsum_nat_neg 1 (summable_int_neg hs2_sum)
      (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num : (1 / 8 : ℝ) < 1) (C := (1 / 8 : ℝ))
      fun j ↦ by
      have hs1_le : s1UnitReal (-(j + 2 : ℤ)) ≤ 0 := by
        dsimp only [s1UnitReal]; exact div_nonpos_of_nonpos_of_nonneg
          (kron_neg_nonpos (by norm_num) (by norm_num) (j + 1)) (by positivity)
      have h0 : 0 ≤ (1 / 4 : ℝ) ^ (-(j + 2 : ℤ)) := by positivity
      have hs1_s2 : s1UnitReal (-(j + 2 : ℤ)) ≤ s2UnitReal (-(j + 2 : ℤ)) := by
        dsimp only [s2UnitReal]; exact (le_div_iff₀ (by linarith)).mpr (by nlinarith)
      simpa only [show -(↑(j + 1) + 1 : ℤ) = -(j + 2 : ℤ) by omega, neg_mul] using
        (s1UnitReal_neg_tail_le j).trans hs1_s2
    have h0_val : s2UnitReal 0 = 3 / 4 := by
      simp only [s2UnitReal, s1UnitReal, kronReal]; norm_num
    have hm1_val : s2UnitReal (-1) = -6 / 7 := by
      simp only [s2UnitReal, s1UnitReal, kronReal]; norm_num
    rw [Finset.sum_range_one, Nat.cast_zero, h0_val] at hnat_ge
    rw [Finset.sum_range_one, show (-(↑(0 : ℕ) + 1 : ℤ)) = -1 from rfl, hm1_val] at hneg_ge
    linarith
  rw [hLHS_cast, ← Complex.ofReal_tsum, hRHS_real, ne_eq, Complex.ofReal_inj]
  linarith [kronReal_sum_le]

private noncomputable def rogUnitReal (n m : ℤ) : ℝ :=
  aRog n * bRog m / (1 + (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (n + m))

/-- Open-unit-disk counterexample to the Rogers-type Kronecker extension (`main.tex:923–926`) at
$q = 1/4$ ($\tau = i \log 4 / (2\pi)$), $y_r = z_r = i \log 2 / 2$,
$x_r = w_r = i \log 3 / 2$, $\alpha = -1/2$ ($0 < \lvert\alpha\rvert < 1$):
all Kronecker hypotheses and nonvanishing denominators hold and the double sum converges to a
strictly negative real number, whereas the right-hand side vanishes. -/
theorem discrepancy_kronecker_step3_rogers_unit_disk :
    (let τ : ℂ := Complex.I * (Real.log 4 / (2 * Real.pi))
    let q : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ)
    let y_r : ℂ := Complex.I * (Real.log 2 / 2)
    let z_r : ℂ := Complex.I * (Real.log 2 / 2)
    let x_r : ℂ := Complex.I * (Real.log 3 / 2)
    let w_r : ℂ := Complex.I * (Real.log 3 / 2)
    let α : ℂ := -1 / 2
    0 < τ.im ∧ 0 < y_r.im ∧ y_r.im < Real.pi * τ.im ∧ 0 < w_r.im ∧ w_r.im < Real.pi * τ.im ∧
      α ≠ 0 ∧ ‖α‖ < 1 ∧ jacobiTheta₁ y_r τ ≠ 0 ∧ jacobiTheta₁ z_r τ ≠ 0 ∧
      jacobiTheta₁ x_r τ ≠ 0 ∧ jacobiTheta₁ w_r τ ≠ 0 ∧
      1 - q ^ 2 * α * Complex.exp (2 * Complex.I * (z_r + w_r)) ≠ 0 ∧
      (∀ n : ℤ, 1 - q ^ n * Complex.exp (2 * Complex.I * z_r) ≠ 0) ∧
      (∀ m : ℤ, 1 - q ^ m * Complex.exp (2 * Complex.I * x_r) ≠ 0) ∧
      (∀ k : ℤ, 1 - q ^ k * α ≠ 0) ∧
      Summable (Function.uncurry fun n m : ℤ ↦
        Complex.exp (2 * Complex.I * ((n : ℂ) * z_r + (m : ℂ) * w_r)) /
          ((1 - q ^ n * Complex.exp (2 * Complex.I * z_r)) *
            (1 - q ^ m * Complex.exp (2 * Complex.I * x_r)) * (1 - q ^ (n + m) * α))) ∧
      (∑' n : ℤ, ∑' m : ℤ,
        Complex.exp (2 * Complex.I * ((n : ℂ) * z_r + (m : ℂ) * w_r)) /
          ((1 - q ^ n * Complex.exp (2 * Complex.I * z_r)) *
            (1 - q ^ m * Complex.exp (2 * Complex.I * x_r)) * (1 - q ^ (n + m) * α))) ≠
        -(kroneckerFunction y_r z_r τ * kroneckerFunction x_r w_r τ) /
          (4 * (1 - q ^ 2 * α * Complex.exp (2 * Complex.I * (z_r + w_r))))) := by
  intro τ q y_r z_r x_r w_r α
  obtain ⟨⟨hτ, hy0, hyτ, hw0, hwτ⟩, ⟨hy_ne, hx_ne⟩, ⟨hq_val, hy_val, hx_val⟩⟩ := kron_params
  have hq : q = 1 / 4 := hq_val
  have ha_sum : Summable aRog := summable_kron_real (by norm_num) (by norm_num) (by norm_num)
  have hb_sum : Summable bRog := summable_kron_real (by norm_num) (by norm_num) (by norm_num)
  have hrog_sum : Summable (Function.uncurry rogUnitReal) := by
    refine (summable_prod_mul ha_sum hb_sum).norm.of_norm_bounded fun ⟨n, m⟩ ↦ ?_
    have h0 : 0 ≤ (1 / 4 : ℝ) ^ (n + m) := by positivity
    rw [Function.uncurry_apply_pair]; dsimp only [rogUnitReal]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
      abs_of_pos (by linarith : 0 < 1 + (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (n + m))]
    exact div_le_self (abs_nonneg _) (by linarith)
  have hLHS_cast : (fun p : ℤ × ℤ ↦
      Complex.exp (2 * Complex.I * ((p.1 : ℂ) * z_r + (p.2 : ℂ) * w_r)) /
        ((1 - q ^ p.1 * Complex.exp (2 * Complex.I * z_r)) *
          (1 - q ^ p.2 * Complex.exp (2 * Complex.I * x_r)) * (1 - q ^ (p.1 + p.2) * α))) =
      fun p : ℤ × ℤ ↦ ((rogUnitReal p.1 p.2 : ℝ) : ℂ) := by
    ext ⟨n, m⟩; dsimp only [rogUnitReal, aRog, bRog, α]
    rw [show 2 * Complex.I * ((n : ℂ) * z_r + (m : ℂ) * w_r) =
        2 * (n : ℂ) * Complex.I * kronY + 2 * (m : ℂ) * Complex.I * kronZ by
        dsimp only [z_r, w_r, kronY, kronZ]; ring, Complex.exp_add, exp_two_mul_int_I,
      exp_two_mul_int_I, hq, show z_r = kronY from rfl, show x_r = kronZ from rfl, hy_val, hx_val]
    push_cast; rw [div_mul_div_comm, div_div]; congr 1; ring
  have h1_ne : 1 - q ^ 2 * α * Complex.exp (2 * Complex.I * (z_r + w_r)) ≠ 0 := by
    rw [show 2 * Complex.I * (z_r + w_r) = 2 * Complex.I * kronY + 2 * Complex.I * kronZ by
      dsimp only [z_r, w_r, kronY, kronZ]; ring, Complex.exp_add, hq, hy_val, hx_val]
    norm_num [α]
  have hdz : ∀ n : ℤ, 1 - q ^ n * Complex.exp (2 * Complex.I * z_r) ≠ 0 := fun n ↦ by
    rw [hq, show z_r = kronY from rfl, hy_val]
    simpa using one_sub_quarter_zpow_mul_ne_zero (d := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num) n
  have hdx : ∀ m : ℤ, 1 - q ^ m * Complex.exp (2 * Complex.I * x_r) ≠ 0 := fun m ↦ by
    rw [hq, show x_r = kronZ from rfl, hx_val]
    simpa using one_sub_quarter_zpow_mul_ne_zero (d := 1 / 3) (by norm_num) (by norm_num)
      (by norm_num) m
  have hda : ∀ k : ℤ, 1 - q ^ k * α ≠ 0 := fun k ↦ by
    rw [hq, show α = -((1 / 2 : ℝ) : ℂ) by norm_num [α]]
    simpa [sub_eq_add_neg, mul_neg, mul_comm] using
      one_add_pos_mul_quarter_zpow_ne_zero (c := 1 / 2) (by norm_num) k
  refine ⟨hτ, hy0, hyτ, hw0, hwτ, by norm_num [α], by norm_num [α], hy_ne, hy_ne, hx_ne, hx_ne,
    h1_ne, hdz, hdx, hda,
    by rw [show (Function.uncurry _) = _ from hLHS_cast]
       exact Complex.ofRealCLM.summable hrog_sum, ?_⟩
  have hRHS_zero : -(kroneckerFunction y_r z_r τ * kroneckerFunction x_r w_r τ) /
      (4 * (1 - q ^ 2 * α * Complex.exp (2 * Complex.I * (z_r + w_r)))) = ((0 : ℝ) : ℂ) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hzy : z_r + y_r = 0 + (Real.pi : ℂ) * τ := by
      dsimp only [z_r, y_r, τ]
      rw [show Real.log 4 = 2 * Real.log 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num]
      push_cast; field_simp [hpi]; ring
    have htheta_zero : jacobiTheta₁ (z_r + y_r) τ = 0 := by
      rw [hzy, show τ = kronTau from rfl, jacobiTheta₁_add_pi_mul_tau hτ 0, jacobiTheta₁_zero]
      simp
    rw [kroneckerFunction_eq_zero_of_theta_add_eq_zero htheta_zero]
    simp
  have hLHS_neg : ∑' n : ℤ, ∑' m : ℤ, rogUnitReal n m < 0 := by
    rw [tsum_prod_int_split hrog_sum]
    have ha_nat := summable_int_nat ha_sum; have hb_nat := summable_int_nat hb_sum
    have ha0 (n : ℕ) : 0 ≤ aRog n := by
      dsimp only [aRog]; have hpow : (1 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact div_nonneg (by positivity) (by rw [zpow_natCast]; linarith)
    have hb0 (m : ℕ) : 0 ≤ bRog m := by
      dsimp only [bRog]; have hpow : (1 / 4 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact div_nonneg (by positivity) (by rw [zpow_natCast]; linarith)
    have hQpp : ∑' n : ℕ, ∑' m : ℕ, rogUnitReal n m ≤ 45 / 7 := by
      have hf_pp := summable_nn hrog_sum; have hab_nat := ha_nat.mul_of_nonneg hb_nat ha0 hb0
      have hts := hf_pp.tsum_le_tsum (fun ⟨n, m⟩ ↦ by
        dsimp only [rogUnitReal]; have h0 : 0 ≤ (1 / 4 : ℝ) ^ ((n : ℤ) + (m : ℤ)) := by positivity
        exact div_le_self (mul_nonneg (ha0 n) (hb0 m)) (by linarith)) hab_nat
      rw [← ha_nat.tsum_mul_tsum hb_nat hab_nat, hf_pp.tsum_prod] at hts
      have ha_le := kron_nat_sum_le (r := 1 / 2) (d := 1 / 2) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) ha_nat
      have hb_le := kron_nat_sum_le (r := 1 / 3) (d := 1 / 3) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hb_nat
      dsimp only [aRog, bRog] at ha_le hb_le hts; norm_num at ha_le hb_le
      exact hts.trans
        ((mul_le_mul ha_le hb_le (tsum_nonneg hb0) (by norm_num)).trans_eq (by norm_num))
    have hQpn : ∑' n : ℕ, ∑' k : ℕ, rogUnitReal n (-(k + 1 : ℤ)) ≤ -2494 / 217 := by
      have hf_pn := summable_pn hrog_sum
      have houter : Summable fun n : ℕ ↦ ∑' k : ℕ, rogUnitReal n (-(k + 1 : ℤ)) :=
        (hf_pn.hasSum.prod_fiberwise fun n ↦ (hf_pn.prod_factor n).hasSum).summable
      have hneg (n k : ℕ) : rogUnitReal n (-(k + 1 : ℤ)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (ha0 n) (kron_neg_nonpos (by norm_num) (by norm_num) k))
        (by positivity)
      have h1 := (tsum_nat_le_sum_range_of_nonpos 3 houter fun n ↦ tsum_nonpos (hneg n)).trans
        (Finset.sum_le_sum fun n _ ↦ by
          simpa only [Finset.sum_range_one, Nat.cast_zero, zero_add] using
            tsum_nat_le_sum_range_of_nonpos 1 (g := fun k : ℕ ↦ rogUnitReal n (-(k + 1 : ℤ)))
              (hf_pn.prod_factor n) (hneg n))
      exact h1.trans_eq (by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          rogUnitReal, aRog, bRog]; norm_num)
    have hQnp : ∑' j : ℕ, ∑' m : ℕ, rogUnitReal (-(j + 1 : ℤ)) m ≤ 0 :=
      tsum_nonpos fun j ↦ tsum_nonpos fun m ↦ div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (kron_neg_nonpos (by norm_num) (by norm_num) j) (hb0 m))
        (by positivity)
    have hQmm : ∑' j : ℕ, ∑' k : ℕ, rogUnitReal (-(j + 1 : ℤ)) (-(k + 1 : ℤ)) ≤ 288 / 91 := by
      have hg1 := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8)
        (by norm_num)).mul_left (9 / 4 : ℝ)
      have hg2 := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 16) (by norm_num)
      have hg_mm := hg1.mul_of_nonneg hg2 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
      have hf_mm := summable_mm hrog_sum
      have hpt : ∀ p : ℕ × ℕ,
          rogUnitReal (-(p.1 + 1 : ℤ)) (-(p.2 + 1 : ℤ)) ≤
            (9 / 4 : ℝ) * (1 / 8) ^ p.1 * (3 / 16) ^ p.2 := fun ⟨j, k⟩ ↦ by
        have hpos1 : 0 < 1 + (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (-(j + 1 : ℤ) + -(k + 1 : ℤ)) := by
          positivity
        have hpos2 : 0 < 1 + (1 / 4 : ℝ) ^ (-(j + 1 : ℤ) + -(k + 1 : ℤ)) := by positivity
        have hnum_nn : 0 ≤ aRog (-(j + 1 : ℤ)) * bRog (-(k + 1 : ℤ)) :=
          mul_nonneg_of_nonpos_of_nonpos
            (kron_neg_nonpos (by norm_num) (by norm_num) j)
            (kron_neg_nonpos (by norm_num) (by norm_num) k)
        have hden : 1 + (1 / 4 : ℝ) ^ (-(j + 1 : ℤ) + -(k + 1 : ℤ)) ≤
            2 * (1 + (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (-(j + 1 : ℤ) + -(k + 1 : ℤ))) := by linarith
        have hle2 : rogUnitReal (-(j + 1 : ℤ)) (-(k + 1 : ℤ)) ≤
            2 * rogReal (-(j + 1 : ℤ)) (-(k + 1 : ℤ)) := by
          dsimp only [rogUnitReal, rogReal]
          rw [mul_div_assoc', div_le_div_iff₀ hpos1 hpos2]
          nlinarith
        linarith [rogReal_neg_neg_le j k]
      have hts := hf_mm.tsum_le_tsum hpt hg_mm
      rw [← hg1.tsum_mul_tsum hg2 hg_mm, tsum_mul_left,
        tsum_geometric_of_lt_one (by norm_num) (by norm_num),
        tsum_geometric_of_lt_one (by norm_num) (by norm_num), hf_mm.tsum_prod] at hts
      exact hts.trans_eq (by norm_num)
    linarith
  rw [tsum_double_ofReal hLHS_cast, hRHS_zero, ne_eq, Complex.ofReal_inj]; exact hLHS_neg.ne

end Papers.arxiv_2507_15160

end
