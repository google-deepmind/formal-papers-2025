module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minoru Wakimoto, "A note on modular
   properties of non-principal and non-coprincipal admissible $C^{(1)}_2$-modules of integer
   level", arXiv:2512.10556, https://arxiv.org/abs/2512.10556. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2512_10556.MinimalQHR

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Verified Source Discrepancies (Sections 2–4 & Proposition 5.4)

This module supplies concrete, compiling counterexamples on genuine canonical carriers (satisfying
all standing hypotheses of the paper) for Errata 1–5 documented in
`README.md#formalization-notes` for Minoru Wakimoto (`arXiv:2512.10556`), together with the
Kac theta tail bounds and nonvanishing helpers reused for Errata 6–8 in
`Papers/arxiv_2512_10556/ErrataCounterexamplesQHR.lean`:

1. **Lemma 2.1(3) & Proposition 2.1(2)** (`erratum_lemma_2_1_missing_normalization`): shifting
   an admissible weight by $\delta$ preserves all three conditions (2.2a)–(2.2c) while violating
   the un-normalized formula for $\Lambda + \rho$.
2. **Proposition 2.1(3)** (`erratum_prop_2_1_missing_u_factor`): at $u = 3$, $K = -7/3$,
   $(n_1, n_2) = (1, 2)$, the printed second index $2(K+3) - n_2 = -2/3$ is negative and
   non-integral, whereas the repaired index $2 u (K+3) - n_2 = 2$ yields an admissible weight.
3. **Propositions 3.1(2)(i) & 3.3(2)** (`erratum_prop_3_1_time_doubling`,
   `erratum_prop_3_3_time_doubling`): the time-doubled numerator $A'^{[K]}_{n_1,n_2}(\tau,z,t) =
   A^{[K]}_{n_1,n_2}(\tau,z,2t)$ and its quotient $A'/R$ fail $ST^2S$-covariance under
   $Q(z_1, z_2) = z_1^2 + z_2^2$.
4. **Proposition 3.2(1)** (`erratum_prop_3_2_denominator_sign`): the Weyl–Kac denominator $R$
   differs by a minus sign from the printed product containing $\vartheta_{11}(\tau, z_1 - z_2)$.
5. **Section 4 / Proposition 5.4** (`erratum_prop_5_4_printed_t_factor`): the printed minimal
   QHR denominators carrying $e^{4\pi i t}$ fail $ST^2S$-covariance under the $C_2$ norm
   $Q(z) = |z \alpha_2|^2 = 2 z^2$.

All theorems in this file are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public noncomputable section

namespace Papers.arxiv_2512_10556

open Complex Real
open UpperHalfPlane hiding I
open ModularForm hiding eta
open scoped ModularForm MatrixGroups

/-! ### 0. Tail Bounds and Nonvanishing Helpers for Kac Theta Functions at $\tau = i$ -/

/-- Numerical bound $e^{-2\pi} < 1/100$. -/
theorem exp_neg_two_pi_lt : Real.exp (-(2 * π)) < 1 / 100 := by
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  have h6 : (6 : ℝ) < 2 * π := by linarith
  have hexp1 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (5 / 2 : ℝ) ^ (6 : ℕ) < Real.exp 6 := by
    have h1 : Real.exp 6 = (Real.exp 1) ^ (6 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    exact pow_lt_pow_left₀ hexp1 (by positivity) (by norm_num)
  have h100 : (100 : ℝ) < Real.exp (2 * π) := by
    have hlt : Real.exp 6 < Real.exp (2 * π) := Real.exp_lt_exp.mpr h6
    have hnum : (100 : ℝ) < (5 / 2 : ℝ) ^ (6 : ℕ) := by norm_num
    linarith
  rw [Real.exp_neg]
  exact (inv_lt_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)

/-- Numerical bound $1/5 < e^{-\pi/2}$. -/
theorem exp_neg_pi_div_two_gt : (1 / 5 : ℝ) < Real.exp (-(π / 2)) := by
  have hpi : π < 3.15 := Real.pi_lt_d2
  have hexp : Real.exp (π / 2) < 5 := by
    have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have h2 : Real.exp (π / 2) < Real.exp (8 / 5 : ℝ) := Real.exp_lt_exp.mpr (by linarith)
    have hpow : Real.exp (8 / 5 : ℝ) ^ (5 : ℕ) = (Real.exp 1) ^ (8 : ℕ) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    have hlt5 : (Real.exp 1) ^ (8 : ℕ) < (5 : ℝ) ^ (5 : ℕ) := by
      have : (Real.exp 1) ^ (8 : ℕ) < (2.72 : ℝ) ^ (8 : ℕ) :=
        pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
      linarith [show (2.72 : ℝ) ^ (8 : ℕ) < (5 : ℝ) ^ (5 : ℕ) by norm_num]
    have h5 : Real.exp (8 / 5 : ℝ) < 5 := by
      by_contra hge
      push Not at hge
      have := pow_le_pow_left₀ (by norm_num) hge 5
      rw [hpow] at this
      linarith
    linarith
  rw [Real.exp_neg]
  exact (lt_inv_comm₀ (by norm_num) (Real.exp_pos _)).mpr (by linarith)

/-- Numerical bound $e^{-9\pi/8} < 1/20$. -/
theorem exp_neg_nine_pi_div_eight_lt : Real.exp (-(9 * π / 8)) < 1 / 20 := by
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  have h1 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlt : (20 : ℝ) < Real.exp (9 * π / 8) := by
    have h3 : Real.exp (27 / 8 : ℝ) < Real.exp (9 * π / 8) := Real.exp_lt_exp.mpr (by linarith)
    have hpow : Real.exp (27 / 8 : ℝ) ^ (8 : ℕ) = (Real.exp 1) ^ (27 : ℕ) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    have hge : (20 : ℝ) ^ (8 : ℕ) < (Real.exp 1) ^ (27 : ℕ) := by
      have : (5 / 2 : ℝ) ^ (27 : ℕ) < (Real.exp 1) ^ (27 : ℕ) :=
        pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
      linarith [show (20 : ℝ) ^ (8 : ℕ) < (5 / 2 : ℝ) ^ (27 : ℕ) by norm_num]
    have h20 : (20 : ℝ) < Real.exp (27 / 8 : ℝ) := by
      by_contra hle
      push Not at hle
      have := pow_le_pow_left₀ (Real.exp_pos _).le hle 8
      rw [hpow] at this
      linarith
    linarith
  rw [Real.exp_neg]
  exact (inv_lt_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)

/-- Numerical bound $1/6 < e^{-9\pi/16}$. -/
theorem exp_neg_nine_pi_div_sixteen_gt : (1 / 6 : ℝ) < Real.exp (-(9 * π / 16)) := by
  have hpi : π < 3.15 := Real.pi_lt_d2
  have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have hexp : Real.exp (9 * π / 16) < 6 := by
    have hlt : Real.exp (9 * π / 16) < Real.exp (16 / 9 : ℝ) := Real.exp_lt_exp.mpr (by linarith)
    have hpow : Real.exp (16 / 9 : ℝ) ^ (9 : ℕ) = (Real.exp 1) ^ (16 : ℕ) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    have h16 : (Real.exp 1) ^ (16 : ℕ) < (6 : ℝ) ^ (9 : ℕ) := by
      have : (Real.exp 1) ^ (16 : ℕ) < (2.72 : ℝ) ^ (16 : ℕ) :=
        pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
      linarith [show (2.72 : ℝ) ^ (16 : ℕ) < (6 : ℝ) ^ (9 : ℕ) by norm_num]
    have h6 : Real.exp (16 / 9 : ℝ) < 6 := by
      by_contra hge
      push Not at hge
      have := pow_le_pow_left₀ (by norm_num) hge 9
      rw [hpow] at this
      linarith
    linarith
  rw [Real.exp_neg]
  exact (lt_inv_comm₀ (by norm_num) (Real.exp_pos _)).mpr (by linarith)

/-- Numerical bound $e^{-25\pi/16} < 1/50$. -/
theorem exp_neg_25_pi_div_sixteen_lt : Real.exp (-(25 * π / 16)) < 1 / 50 := by
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  have h1 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlt : (50 : ℝ) < Real.exp (25 * π / 16) := by
    have h4 : Real.exp (9 / 2 : ℝ) < Real.exp (25 * π / 16) := Real.exp_lt_exp.mpr (by linarith)
    have hpow : Real.exp (9 / 2 : ℝ) ^ (2 : ℕ) = (Real.exp 1) ^ (9 : ℕ) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    have hge : (50 : ℝ) ^ (2 : ℕ) < (Real.exp 1) ^ (9 : ℕ) := by
      have : (5 / 2 : ℝ) ^ (9 : ℕ) < (Real.exp 1) ^ (9 : ℕ) :=
        pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
      linarith [show (50 : ℝ) ^ (2 : ℕ) < (5 / 2 : ℝ) ^ (9 : ℕ) by norm_num]
    have h50 : (50 : ℝ) < Real.exp (9 / 2 : ℝ) := by
      by_contra hle
      push Not at hle
      have := pow_le_pow_left₀ (Real.exp_pos _).le hle 2
      rw [hpow] at this
      linarith
    linarith
  rw [Real.exp_neg]
  exact (inv_lt_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)

private lemma norm_kacTheta_term_I (j : ℤ) (m : ℕ) (z : ℝ) (n : ℤ) :
    ‖cexp (2 * π * I * (m : ℂ) * ((n : ℂ) + (j : ℂ) / (2 * (m : ℂ))) * (z : ℂ) +
        2 * π * I * (m : ℂ) * ((n : ℂ) + (j : ℂ) / (2 * (m : ℂ))) ^ 2 *
          (UpperHalfPlane.I : ℂ))‖ =
      Real.exp (-(2 * π * (m : ℝ) * ((n : ℝ) + (j : ℝ) / (2 * (m : ℝ))) ^ 2)) := by
  rw [Complex.norm_exp]
  congr 1
  have hre :
      (2 * π * I * (m : ℂ) * ((n : ℂ) + (j : ℂ) / (2 * (m : ℂ))) * (z : ℂ)).re = 0 := by
    have hr : (((2 * π * (m : ℝ) * ((n : ℝ) + (j : ℝ) / (2 * (m : ℝ))) * z : ℝ) : ℂ) * I) =
        2 * π * I * (m : ℂ) * ((n : ℂ) + (j : ℂ) / (2 * (m : ℂ))) * (z : ℂ) := by
      push_cast; ring
    rw [← hr, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hre2 :
      (2 * π * I * (m : ℂ) * ((n : ℂ) + (j : ℂ) / (2 * (m : ℂ))) ^ 2 * I).re =
        -(2 * π * (m : ℝ) * ((n : ℝ) + (j : ℝ) / (2 * (m : ℝ))) ^ 2) := by
    have hr :
        ((-(2 * π * (m : ℝ) * ((n : ℝ) + (j : ℝ) / (2 * (m : ℝ))) ^ 2) : ℝ) : ℂ) =
          2 * π * I * (m : ℂ) * ((n : ℂ) + (j : ℂ) / (2 * (m : ℂ))) ^ 2 * I := by
      push_cast
      calc
        -(2 * (π : ℂ) * (m : ℂ) * ((n : ℂ) + (j : ℂ) / (2 * (m : ℂ))) ^ 2)
            = 2 * (π : ℂ) * (m : ℂ) * ((n : ℂ) + (j : ℂ) / (2 * (m : ℂ))) ^ 2 * (I * I) := by
                rw [Complex.I_mul_I]; ring
        _ = 2 * (π : ℂ) * I * (m : ℂ) * ((n : ℂ) + (j : ℂ) / (2 * (m : ℂ))) ^ 2 * I := by ring
    rw [← hr, Complex.ofReal_re]
  rw [UpperHalfPlane.coe_I, Complex.add_re, hre, hre2, zero_add]

/-- Uniform tail estimate for `kacTheta j m I z`: for $m \ge 4$, $|j| \le m$, and real $z$,
the sum of all nonzero terms $n \ne 0$ has norm strictly less than $1/40$. -/
theorem norm_kacTheta_I_sub_zero_term_lt {m : ℕ} (hm : 4 ≤ m) {j : ℤ}
    (hj : |j| ≤ (m : ℤ)) (z : ℝ) :
    ‖kacTheta j m UpperHalfPlane.I (z : ℂ) -
        cexp (2 * π * I * (m : ℂ) * ((j : ℂ) / (2 * (m : ℂ))) * (z : ℂ) +
          2 * π * I * (m : ℂ) * ((j : ℂ) / (2 * (m : ℂ))) ^ 2 * (UpperHalfPlane.I : ℂ))‖ <
      1 / 40 := by
  have hm0 : 0 < m := by omega
  let f : ℤ → ℂ := fun n ↦
    cexp (2 * π * I * (m : ℂ) * ((n : ℂ) + (j : ℂ) / (2 * (m : ℂ))) * (z : ℂ) +
      2 * π * I * (m : ℂ) * ((n : ℂ) + (j : ℂ) / (2 * (m : ℂ))) ^ 2 * (UpperHalfPlane.I : ℂ))
  have hf : Summable f := summable_kacTheta_term hm0 j UpperHalfPlane.I (z : ℂ)
  have hsub : kacTheta j m UpperHalfPlane.I (z : ℂ) - f 0 =
      (∑' k : ℕ, f ((k : ℤ) + 1)) + ∑' k : ℕ, f (-((k : ℤ) + 1)) := by
    have hsplit : ∑' n : ℤ, f n =
        f 0 + (∑' k : ℕ, f ((k : ℤ) + 1)) + ∑' k : ℕ, f (-((k : ℤ) + 1)) := by
      have h1 := tsum_of_nat_of_neg_add_one (f := f)
        (hf.comp_injective Int.ofNat_injective)
        (hf.comp_injective fun a b h ↦ by omega)
      have hnat := (hf.comp_injective Int.ofNat_injective).tsum_eq_zero_add
      simp only [Function.comp_apply, Int.ofNat_eq_natCast] at hnat
      rw [h1, hnat]
      have hpos : (∑' k : ℕ, f ↑(k + 1)) = ∑' k : ℕ, f ((k : ℤ) + 1) :=
        tsum_congr fun k ↦ by push_cast; rfl
      rw [hpos]; simp
    rw [kacTheta_apply]
    change (∑' n : ℤ, f n) - f 0 = _
    rw [hsplit]; ring
  have hterm_le : ∀ (n : ℤ), n ≠ 0 →
      ‖f n‖ ≤ (Real.exp (-(2 * π))) ^ (n.natAbs) := by
    intro n hn
    rw [norm_kacTheta_term_I, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hmR : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have ha : |(j : ℝ) / (2 * (m : ℝ))| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * (m : ℝ)),
        div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (m : ℝ))]
      have hjR : |(j : ℝ)| ≤ (m : ℝ) := by exact_mod_cast hj
      linarith
    have habs : ((n.natAbs : ℝ) - 1 / 2) ≤ |(n : ℝ) + (j : ℝ) / (2 * (m : ℝ))| := by
      have htri := abs_sub_abs_le_abs_add (n : ℝ) ((j : ℝ) / (2 * (m : ℝ)))
      have hnabs : |(n : ℝ)| = (n.natAbs : ℝ) := by simp [Int.cast_abs]
      linarith
    have hnat1 : (1 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hn
    have hsq1 : ((n.natAbs : ℝ) - 1 / 2) ^ 2 ≤ ((n : ℝ) + (j : ℝ) / (2 * (m : ℝ))) ^ 2 := by
      rw [← sq_abs ((n : ℝ) + (j : ℝ) / (2 * (m : ℝ)))]
      exact sq_le_sq' (by linarith) habs
    have hsq2 : (n.natAbs : ℝ) / 4 ≤ ((n.natAbs : ℝ) - 1 / 2) ^ 2 := by nlinarith
    have hpi : (0 : ℝ) < π := Real.pi_pos
    have hprod : 2 * π * (n.natAbs : ℝ) ≤
        2 * π * (m : ℝ) * ((n : ℝ) + (j : ℝ) / (2 * (m : ℝ))) ^ 2 := by
      have h1 : (n.natAbs : ℝ) ≤ (m : ℝ) * ((n : ℝ) + (j : ℝ) / (2 * (m : ℝ))) ^ 2 := by nlinarith
      nlinarith
    linarith
  set r : ℝ := Real.exp (-(2 * π))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hrlt : r < 1 / 100 := exp_neg_two_pi_lt
  have hr1 : r < 1 := by linarith
  have hgeom : Summable (fun k : ℕ ↦ r ^ (k + 1)) := by
    simpa [pow_succ'] using (summable_geometric_of_lt_one hr0 hr1).mul_left r
  have hgeom_sum : ∑' k : ℕ, r ^ (k + 1) = r / (1 - r) := by
    simp only [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  have hpos_le : ‖∑' k : ℕ, f ((k : ℤ) + 1)‖ ≤ r / (1 - r) := by
    calc ‖∑' k : ℕ, f ((k : ℤ) + 1)‖
        ≤ ∑' k : ℕ, ‖f ((k : ℤ) + 1)‖ := norm_tsum_le_tsum_norm
            (hf.norm.comp_injective fun a b h ↦ by omega)
      _ ≤ ∑' k : ℕ, r ^ (k + 1) :=
          Summable.tsum_le_tsum (fun k ↦ by
            have h := hterm_le ((k : ℤ) + 1) (by omega)
            have habs : ((k : ℤ) + 1).natAbs = k + 1 := by omega
            rwa [habs] at h)
            (hf.norm.comp_injective fun a b h ↦ by omega) hgeom
      _ = r / (1 - r) := hgeom_sum
  have hneg_le : ‖∑' k : ℕ, f (-((k : ℤ) + 1))‖ ≤ r / (1 - r) := by
    calc ‖∑' k : ℕ, f (-((k : ℤ) + 1))‖
        ≤ ∑' k : ℕ, ‖f (-((k : ℤ) + 1))‖ := norm_tsum_le_tsum_norm
            (hf.norm.comp_injective fun a b h ↦ by omega)
      _ ≤ ∑' k : ℕ, r ^ (k + 1) :=
          Summable.tsum_le_tsum (fun k ↦ by
            have h := hterm_le (-((k : ℤ) + 1)) (by omega)
            have habs : (-((k : ℤ) + 1)).natAbs = k + 1 := by omega
            rwa [habs] at h)
            (hf.norm.comp_injective fun a b h ↦ by omega) hgeom
      _ = r / (1 - r) := hgeom_sum
  have hf0 : f 0 =
      cexp (2 * π * I * (m : ℂ) * ((j : ℂ) / (2 * (m : ℂ))) * (z : ℂ) +
        2 * π * I * (m : ℂ) * ((j : ℂ) / (2 * (m : ℂ))) ^ 2 * (UpperHalfPlane.I : ℂ)) := by
    simp [f]
  rw [← hf0, hsub]
  have hbound : 2 * (r / (1 - r)) < 1 / 40 := by
    have hdenom : 99 / 100 < 1 - r := by linarith
    have hdiv : r / (1 - r) < (1 / 100) / (99 / 100) :=
      div_lt_div₀ hrlt hdenom.le (by positivity) (by linarith)
    linarith
  exact lt_of_le_of_lt ((norm_add_le _ _).trans (by linarith)) hbound

/-- Explicit form of the $n = 0$ term of `kacTheta j m I z`. -/
theorem kacTheta_zero_term_eq (j : ℤ) {m : ℕ} (hm : 0 < m) (z : ℝ) :
    cexp (2 * π * I * (m : ℂ) * ((j : ℂ) / (2 * (m : ℂ))) * (z : ℂ) +
      2 * π * I * (m : ℂ) * ((j : ℂ) / (2 * (m : ℂ))) ^ 2 * (UpperHalfPlane.I : ℂ)) =
    ((Real.exp (-(π * (j : ℝ) ^ 2 / (2 * (m : ℝ)))) : ℝ) : ℂ) *
      cexp (π * I * (j : ℂ) * (z : ℂ)) := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  have hI2 : (I : ℂ) ^ 2 = -1 := by rw [sq, Complex.I_mul_I]
  simp only [UpperHalfPlane.coe_I]
  push_cast
  field_simp [hmC]
  ring_nf
  rw [hI2]
  ring

/-- At $\tau = i$ and $z = 0$, every Kac theta function is strictly positive real. -/
theorem kacTheta_I_zero_re_pos (j : ℤ) {m : ℕ} (hm : 0 < m) :
    0 < (kacTheta j m UpperHalfPlane.I 0).re ∧ (kacTheta j m UpperHalfPlane.I 0).im = 0 := by
  rw [kacTheta_apply]
  let g : ℤ → ℝ := fun n ↦
    Real.exp (-(2 * π * (m : ℝ) * ((n : ℝ) + (j : ℝ) / (2 * (m : ℝ))) ^ 2))
  have hterm : ∀ n : ℤ,
      cexp (2 * π * I * (m : ℂ) * ((n : ℂ) + (j : ℂ) / (2 * (m : ℂ))) * 0 +
        2 * π * I * (m : ℂ) * ((n : ℂ) + (j : ℂ) / (2 * (m : ℂ))) ^ 2 *
          (UpperHalfPlane.I : ℂ)) = (g n : ℂ) := by
    intro n
    simp only [g, Complex.ofReal_exp]
    congr 1
    simp only [UpperHalfPlane.coe_I, mul_zero, zero_add]
    have hI2 : (I : ℂ) ^ 2 = -1 := by rw [sq, Complex.I_mul_I]
    push_cast
    ring_nf
    rw [hI2]
    ring
  simp_rw [hterm]
  have hsC : Summable (fun n : ℤ ↦ (g n : ℂ)) := by
    have hs := summable_kacTheta_term hm j UpperHalfPlane.I 0
    simpa only [hterm] using hs
  have hsR : Summable g := by
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using Complex.reCLM.summable hsC
  have htsum : (∑' n : ℤ, (g n : ℂ)) = ((∑' n : ℤ, g n : ℝ) : ℂ) :=
    (Complex.ofRealCLM.map_tsum hsR).symm
  rw [htsum, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨hsR.tsum_pos (fun n ↦ (Real.exp_pos _).le) 0 (Real.exp_pos _), rfl⟩

/-- Nonvanishing of `kacTheta j₁ m I z - kacTheta j₂ m I z` when the $n = 0$ term of `j₂`
strictly dominates that of `j₁` by more than `1/20`. -/
theorem kacTheta_I_sub_ne_zero_of_dom {m : ℕ} (hm : 4 ≤ m) {j₁ j₂ : ℤ}
    (hj₁ : |j₁| ≤ (m : ℤ)) (hj₂ : |j₂| ≤ (m : ℤ)) (z : ℝ)
    (hdom : 1 / 20 <
      Real.exp (-(π * (j₂ : ℝ) ^ 2 / (2 * (m : ℝ)))) -
        Real.exp (-(π * (j₁ : ℝ) ^ 2 / (2 * (m : ℝ))))) :
    kacTheta j₁ m UpperHalfPlane.I (z : ℂ) - kacTheta j₂ m UpperHalfPlane.I (z : ℂ) ≠ 0 := by
  have hm0 : 0 < m := by omega
  have h1 := norm_kacTheta_I_sub_zero_term_lt hm hj₁ z
  have h2 := norm_kacTheta_I_sub_zero_term_lt hm hj₂ z
  rw [kacTheta_zero_term_eq j₁ hm0 z] at h1
  rw [kacTheta_zero_term_eq j₂ hm0 z] at h2
  set a := ((Real.exp (-(π * (j₁ : ℝ) ^ 2 / (2 * (m : ℝ)))) : ℝ) : ℂ) *
    cexp (π * I * (j₁ : ℂ) * (z : ℂ))
  set b := ((Real.exp (-(π * (j₂ : ℝ) ^ 2 / (2 * (m : ℝ)))) : ℝ) : ℂ) *
    cexp (π * I * (j₂ : ℂ) * (z : ℂ))
  have hna : ‖a‖ = Real.exp (-(π * (j₁ : ℝ) ^ 2 / (2 * (m : ℝ)))) := by
    simp only [a, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_exp]
    have hre : (π * I * (j₁ : ℂ) * (z : ℂ)).re = 0 := by
      have hr : (((π * (j₁ : ℝ) * z : ℝ) : ℂ) * I) = π * I * (j₁ : ℂ) * (z : ℂ) := by
        push_cast; ring
      rw [← hr]; simp
    rw [hre, Real.exp_zero, mul_one]
  have hnb : ‖b‖ = Real.exp (-(π * (j₂ : ℝ) ^ 2 / (2 * (m : ℝ)))) := by
    simp only [b, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_exp]
    have hre : (π * I * (j₂ : ℂ) * (z : ℂ)).re = 0 := by
      have hr : (((π * (j₂ : ℝ) * z : ℝ) : ℂ) * I) = π * I * (j₂ : ℂ) * (z : ℂ) := by
        push_cast; ring
      rw [← hr]; simp
    rw [hre, Real.exp_zero, mul_one]
  intro heq
  have htri : ‖b‖ - ‖a‖ ≤ ‖a - b‖ := by
    have := norm_sub_norm_le b a
    rwa [norm_sub_rev] at this
  have htri2 : ‖a - b‖ ≤
      ‖kacTheta j₁ m UpperHalfPlane.I (z : ℂ) - a‖ +
        ‖kacTheta j₂ m UpperHalfPlane.I (z : ℂ) - b‖ := by
    have hrewrite : a - b = -(kacTheta j₁ m UpperHalfPlane.I (z : ℂ) - a) +
        (kacTheta j₂ m UpperHalfPlane.I (z : ℂ) - b) := by
      linear_combination heq
    rw [hrewrite]
    exact (norm_add_le _ _).trans (by rw [norm_neg])
  linarith

/-- Symmetric version of `kacTheta_I_sub_ne_zero_of_dom` when `j₁` dominates `j₂`. -/
theorem kacTheta_I_sub_ne_zero_of_dom_left {m : ℕ} (hm : 4 ≤ m) {j₁ j₂ : ℤ}
    (hj₁ : |j₁| ≤ (m : ℤ)) (hj₂ : |j₂| ≤ (m : ℤ)) (z : ℝ)
    (hdom : 1 / 20 <
      Real.exp (-(π * (j₁ : ℝ) ^ 2 / (2 * (m : ℝ)))) -
        Real.exp (-(π * (j₂ : ℝ) ^ 2 / (2 * (m : ℝ))))) :
    kacTheta j₁ m UpperHalfPlane.I (z : ℂ) - kacTheta j₂ m UpperHalfPlane.I (z : ℂ) ≠ 0 :=
  fun h ↦ kacTheta_I_sub_ne_zero_of_dom hm hj₂ hj₁ z hdom (by linear_combination -h)

/-- Exact evaluation of `denom ST2S (ST2S⁻¹ • I)`. -/
theorem denom_ST2S_inv_I :
    UpperHalfPlane.denom ModularGroup.ST2S ((ModularGroup.ST2S⁻¹ • UpperHalfPlane.I : ℍ) : ℂ) =
      (-1 + 2 * I) / 5 := by
  let B : SL(2, ℤ) := ModularGroup.ST2S⁻¹
  have hdet : 0 < (B : GL (Fin 2) ℝ).det.val := by simp
  have hcoc : UpperHalfPlane.denom (ModularGroup.ST2S * B : SL(2, ℤ)) UpperHalfPlane.I =
      UpperHalfPlane.denom ModularGroup.ST2S (B • UpperHalfPlane.I : ℍ) *
        UpperHalfPlane.denom B UpperHalfPlane.I := by
    rw [show ((ModularGroup.ST2S * B : SL(2, ℤ)) : GL (Fin 2) ℝ) =
        (ModularGroup.ST2S : GL (Fin 2) ℝ) * (B : GL (Fin 2) ℝ) by simp,
      UpperHalfPlane.denom_cocycle _ _ UpperHalfPlane.I.im_ne_zero]
    congr 1; rw [ModularGroup.sl_moeb, UpperHalfPlane.coe_smul_of_det_pos hdet]
  have hone : UpperHalfPlane.denom (ModularGroup.ST2S * B : SL(2, ℤ)) UpperHalfPlane.I = 1 := by
    change UpperHalfPlane.denom (ModularGroup.ST2S * ModularGroup.ST2S⁻¹ : SL(2, ℤ))
      UpperHalfPlane.I = 1
    rw [mul_inv_cancel, ModularGroup.denom_apply]
    simp
  have hinv : UpperHalfPlane.denom B UpperHalfPlane.I = -2 * I - 1 := by
    rw [ModularGroup.denom_apply]
    have hcoe := ModularGroup.ST2S_inv_coe
    have h10 : B 1 0 = -2 := by
      have := congrFun (congrFun hcoe 1) 0; simpa [B] using this
    have h11 : B 1 1 = -1 := by
      have := congrFun (congrFun hcoe 1) 1; simpa [B] using this
    rw [h10, h11, UpperHalfPlane.coe_I]
    push_cast; ring
  have hd_ne : (-2 * I - 1 : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  have hprod :
      UpperHalfPlane.denom ModularGroup.ST2S (B • UpperHalfPlane.I : ℍ) * (-2 * I - 1) = 1 := by
    rw [← hinv, ← hcoc, hone]
  have hmul : ((-1 + 2 * I) / 5 : ℂ) * (-2 * I - 1) = 1 := by
    have hI2 : (I : ℂ) ^ 2 = -1 := by rw [sq, Complex.I_mul_I]
    ring_nf; rw [hI2]; ring
  exact mul_right_cancel₀ hd_ne (hprod.trans hmul.symm)

/-- A complex exponential with nonzero real part cannot equal $1$. -/
theorem cexp_ne_one_of_re_ne_zero {w : ℂ} (h : w.re ≠ 0) : cexp w ≠ 1 := by
  intro heq
  have hn := congrArg (fun z : ℂ ↦ ‖z‖) heq
  rw [Complex.norm_exp, norm_one] at hn
  exact h (Real.exp_injective (by rwa [Real.exp_zero]))

private lemma kacTheta_sub_neg_I_ne_zero {m : ℕ} (hm : 4 ≤ m) {j : ℤ}
    (hj : |j| ≤ (m : ℤ)) (z : ℝ)
    (hdom : 1 / 20 < 2 * Real.exp (-(π * (j : ℝ) ^ 2 / (2 * (m : ℝ)))) * |Real.sin (π * j * z)|) :
    kacTheta j m UpperHalfPlane.I (z : ℂ) - kacTheta (-j) m UpperHalfPlane.I (z : ℂ) ≠ 0 := by
  have hm0 : 0 < m := by omega
  have h1 := norm_kacTheta_I_sub_zero_term_lt hm (j := j) hj z
  have h2 := norm_kacTheta_I_sub_zero_term_lt hm (j := -j) (by rwa [abs_neg]) z
  rw [kacTheta_zero_term_eq j hm0 z] at h1
  rw [kacTheta_zero_term_eq (-j) hm0 z] at h2
  set a : ℂ := ((Real.exp (-(π * (j : ℝ) ^ 2 / (2 * (m : ℝ)))) : ℝ) : ℂ) *
    cexp (π * I * (j : ℂ) * (z : ℂ))
  set b : ℂ := ((Real.exp (-(π * ((-j : ℤ) : ℝ) ^ 2 / (2 * (m : ℝ)))) : ℝ) : ℂ) *
    cexp (π * I * ((-j : ℤ) : ℂ) * (z : ℂ))
  have hab : ‖a - b‖ =
      2 * Real.exp (-(π * (j : ℝ) ^ 2 / (2 * (m : ℝ)))) * |Real.sin (π * j * z)| := by
    have hsub : a - b = ((Real.exp (-(π * (j : ℝ) ^ 2 / (2 * (m : ℝ)))) : ℝ) : ℂ) *
        (2 * I * ((Real.sin (π * (j : ℝ) * z) : ℝ) : ℂ)) := by
      simp only [a, b, Int.cast_neg, neg_sq]
      rw [← mul_sub]
      congr 1
      rw [Complex.ofReal_sin, Complex.sin]
      have harg : ((π * (j : ℝ) * z : ℝ) : ℂ) * I = π * I * (j : ℂ) * (z : ℂ) := by
        push_cast; ring
      have harg2 : -((π * (j : ℝ) * z : ℝ) : ℂ) * I = π * I * -(j : ℂ) * (z : ℂ) := by
        push_cast; ring
      rw [harg, harg2]
      have hI2 : (I : ℂ) ^ 2 = -1 := by rw [sq, Complex.I_mul_I]
      field_simp [Complex.I_ne_zero]
      ring_nf
      rw [hI2]
      ring
    rw [hsub, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I,
      Complex.norm_ofNat, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    ring
  intro heq
  have htri : ‖a - b‖ ≤
      ‖kacTheta j m UpperHalfPlane.I (z : ℂ) - a‖ +
        ‖kacTheta (-j) m UpperHalfPlane.I (z : ℂ) - b‖ := by
    have hrewrite : a - b = -(kacTheta j m UpperHalfPlane.I (z : ℂ) - a) +
        (kacTheta (-j) m UpperHalfPlane.I (z : ℂ) - b) := by
      linear_combination heq
    rw [hrewrite]
    exact (norm_add_le _ _).trans (by rw [norm_neg])
  linarith

private lemma c2WeylNumerator_witness_ne_zero :
    c2WeylNumerator (-1) 1 2 UpperHalfPlane.I ![1 / 4, 3 / 8] 0 ≠ 0 := by
  rw [c2WeylNumerator_eq_kacTheta (by norm_num), mul_zero, Complex.exp_zero, one_mul]
  have htoNat : 2 * ((-1 : ℤ) + 3).toNat = 4 := by decide
  rw [htoNat]
  refine mul_ne_zero ?_ ?_
  · have h := kacTheta_sub_neg_I_ne_zero (m := 4) (by norm_num) (j := 1) (by decide) (1 / 4) ?_
    · simpa using h
    · have hsin : Real.sin (π * (1 : ℤ) * (1 / 4)) = √2 / 2 := by
        simpa [mul_one, div_eq_mul_inv] using Real.sin_pi_div_four
      have hexp : (1 / 5 : ℝ) < Real.exp (-(π * ((1 : ℤ) : ℝ) ^ 2 / (2 * (4 : ℕ)))) := by
        refine lt_trans exp_neg_pi_div_two_gt (Real.exp_lt_exp.mpr ?_)
        have := Real.pi_pos; push_cast; linarith
      have hsqrt : (1 : ℝ) < √2 := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      rw [hsin, abs_of_pos (by positivity)]
      nlinarith
  · have h := kacTheta_sub_neg_I_ne_zero (m := 4) (by norm_num) (j := 2) (by decide) (3 / 8) ?_
    · simpa using h
    · have hsin : Real.sin (π * (2 : ℤ) * (3 / 8)) = √2 / 2 := by
        have : π * ((2 : ℤ) : ℝ) * (3 / 8) = π - π / 4 := by push_cast; ring
        rw [this, Real.sin_pi_sub, Real.sin_pi_div_four]
      have hexp : (1 / 5 : ℝ) < Real.exp (-(π * ((2 : ℤ) : ℝ) ^ 2 / (2 * (4 : ℕ)))) := by
        have : -(π * ((2 : ℤ) : ℝ) ^ 2 / (2 * (4 : ℕ))) = -(π / 2) := by push_cast; ring
        rw [this]; exact exp_neg_pi_div_two_gt
      have hsqrt : (1 : ℝ) < √2 := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      rw [hsin, abs_of_pos (by positivity)]
      nlinarith

private lemma c2WeylDenominator_witness_14_38_ne_zero :
    c2WeylDenominator UpperHalfPlane.I ![1 / 4, 3 / 8] 0 ≠ 0 := by
  have h8 : ∀ a : ℤ, ¬ (8 : ℤ) ∣ a → ∀ m n : ℤ,
      (a : ℂ) / 8 ≠ (m : ℂ) * (UpperHalfPlane.I : ℂ) + (n : ℂ) := by
    intro a ha m n h
    have hre : (a : ℝ) / 8 = (n : ℝ) := by
      simpa [UpperHalfPlane.coe_I] using congrArg Complex.re h
    exact ha ⟨n, Int.cast_injective (α := ℝ) (by push_cast; linarith)⟩
  refine c2WeylDenominator_ne_zero UpperHalfPlane.I ![1 / 4, 3 / 8] 0 ?_ ?_ ?_ ?_
  · intro m n
    rw [show (![(1 / 4 : ℂ), 3 / 8] 0) = ((2 : ℤ) : ℂ) / 8 by norm_num]
    exact h8 2 (by decide) m n
  · intro m n
    rw [show (![(1 / 4 : ℂ), 3 / 8] 1) = ((3 : ℤ) : ℂ) / 8 by norm_num]
    exact h8 3 (by decide) m n
  · intro m n
    rw [show (![(1 / 4 : ℂ), 3 / 8] 1 - ![(1 / 4 : ℂ), 3 / 8] 0) = ((1 : ℤ) : ℂ) / 8 by norm_num]
    exact h8 1 (by decide) m n
  · intro m n
    rw [show (![(1 / 4 : ℂ), 3 / 8] 0 + ![(1 / 4 : ℂ), 3 / 8] 1) = ((5 : ℤ) : ℂ) / 8 by norm_num]
    exact h8 5 (by decide) m n

/-! ### 1. Erratum 1: Missing Normalization $(\Lambda \mid \Lambda_0) = 0$ in Lemma 2.1(3) -/

/-- Counterexample to un-normalized Lemma 2.1(3) (`paper:lemma:2025-1031a`): shifting the
admissible weight $\Lambda^{[-1]}_{1,2}$ by $\delta$ preserves all three conditions (2.2a)–(2.2c)
while violating the printed formula for $\Lambda + \rho$ (which implicitly assumes
$(\Lambda \mid \Lambda_0) = 0$). -/
theorem erratum_lemma_2_1_missing_normalization :
    SatisfiesAdmissibleConds 1 (-1 : ℚ) (admissibleWeight (-1 : ℚ) 1 2 + δ) ∧
      ∀ n₁ n₂ : ℕ,
        admissibleWeight (-1 : ℚ) 1 2 + δ + ρ ≠
          (((-1 : ℚ) + 3 : ℚ) : ℂ) • Λ₀ + ((n₁ : ℂ) / 2) • α₁ +
            ((n₂ : ℂ) / 2) • (α₁ + α₂) := by
  have hmem : admissibleWeight (-1 : ℚ) 1 2 ∈ admissibleWeightSet 1 (-1 : ℚ) := by
    have h := (mem_admissibleWeightSet_one_iff (K := -1) (by norm_num)
      (admissibleWeight (-1 : ℚ) 1 2)).mpr
      ⟨1, 2, by decide, by decide, by decide, by decide, by decide, by norm_num⟩
    simpa using h
  have hcond : SatisfiesAdmissibleConds 1 (-1 : ℚ) (admissibleWeight (-1 : ℚ) 1 2) := by
    rw [admissibleWeightSet_def] at hmem
    exact ((isAdmissibleWeight_iff 1 (-1 : ℚ) _).mp hmem).1
  have hδ : ∀ α ∈ realCoroots, c2Inner δ α = 0 := by
    intro α hα
    rw [mem_realCoroots_iff] at hα
    rcases hα with ⟨n, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩ <;>
      simp [c2Inner_def, δ_def, α₁_coroot_eq, α₂_coroot_eq, α₁_def, α₂_def]
  constructor
  · rw [satisfiesAdmissibleConds_iff] at hcond ⊢
    refine ⟨?_, ?_, ?_⟩
    · intro α hα
      have hαr : α ∈ realCoroots := by
        rw [posRealCoroots_def] at hα; exact hα.1
      have heq : c2Inner (admissibleWeight (-1 : ℚ) 1 2 + δ + ρ) α =
          c2Inner (admissibleWeight (-1 : ℚ) 1 2 + ρ) α := by
        rw [show admissibleWeight (-1 : ℚ) 1 2 + δ + ρ =
            admissibleWeight (-1 : ℚ) 1 2 + ρ + δ by abel,
          map_add, LinearMap.add_apply, hδ α hαr, add_zero]
      rw [heq]
      exact hcond.1 α hα
    · ext α
      simp only [integralCoroots_def, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hαr, hZ⟩
        have heq : c2Inner (admissibleWeight (-1 : ℚ) 1 2 + δ + ρ) α =
            c2Inner (admissibleWeight (-1 : ℚ) 1 2 + ρ) α := by
          rw [show admissibleWeight (-1 : ℚ) 1 2 + δ + ρ =
              admissibleWeight (-1 : ℚ) 1 2 + ρ + δ by abel,
            map_add, LinearMap.add_apply, hδ α hαr, add_zero]
        have hZ' : ∃ n : ℤ, c2Inner (admissibleWeight (-1 : ℚ) 1 2 + ρ) α = (n : ℂ) := by
          simpa only [heq] using hZ
        have hmem' : α ∈ integralCoroots (admissibleWeight (-1 : ℚ) 1 2) := by
          rw [integralCoroots_def]; exact ⟨hαr, hZ'⟩
        rwa [hcond.2.1] at hmem'
      · intro hsub
        rw [← hcond.2.1, integralCoroots_def] at hsub
        refine ⟨hsub.1, ?_⟩
        have heq : c2Inner (admissibleWeight (-1 : ℚ) 1 2 + δ + ρ) α =
            c2Inner (admissibleWeight (-1 : ℚ) 1 2 + ρ) α := by
          rw [show admissibleWeight (-1 : ℚ) 1 2 + δ + ρ =
              admissibleWeight (-1 : ℚ) 1 2 + ρ + δ by abel,
            map_add, LinearMap.add_apply, hδ α hsub.1, add_zero]
        simpa only [heq] using hsub.2
    · rw [map_add, LinearMap.add_apply, hcond.2.2]
      simp [c2Inner_def, δ_def]
  · intro n₁ n₂ heq
    have hΛ₀ := congrArg (fun x ↦ c2Inner x Λ₀) heq
    rw [show admissibleWeight (-1 : ℚ) 1 2 + δ + ρ =
        (admissibleWeight (-1 : ℚ) 1 2 + ρ) + δ by abel,
      admissibleWeight_add_ρ] at hΛ₀
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      c2Inner_def, Λ₀_def, δ_def, α₁_def, α₂_def] at hΛ₀
    norm_num at hΛ₀

/-! ### 2. Erratum 2: Missing Factor $u$ in Proposition 2.1(3) -/

/-- Counterexample to printed Proposition 2.1(3) (`paper:prop:2025-1031a`, L695): at $u = 3$,
$K = -7/3$, $(n_1, n_2) = (1, 2)$, the weight $\Lambda^{[-7/3]}_{1,2}$ is admissible, yet the
printed second index $2(K+3) - n_2 = -2/3$ is negative and non-integral, whereas the repaired
index $2 u (K+3) - n_2 = 2$ yields an admissible weight. -/
theorem erratum_prop_2_1_missing_u_factor :
    admissibleWeight (-7 / 3 : ℚ) 1 2 ∈ admissibleWeightSet 3 (-7 / 3 : ℚ) ∧
      2 * ((-7 / 3 : ℚ) + 3) - 2 < 0 ∧
      admissibleWeight (-7 / 3 : ℚ) 3 2 ∈ admissibleWeightSet 3 (-7 / 3 : ℚ) := by
  have heq := prop_admissibleWeightSet_eq (u := 3) (p := 2) (K := -7 / 3)
    (by decide) ⟨1, by decide⟩ (by decide) (by decide) (by norm_num)
  have h12 : admissibleWeight (-7 / 3 : ℚ) 1 2 ∈ admissibleWeightSet 3 (-7 / 3 : ℚ) := by
    rw [heq]; exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide, rfl⟩
  have h32 : admissibleWeight (-7 / 3 : ℚ) 3 2 ∈ admissibleWeightSet 3 (-7 / 3 : ℚ) := by
    rw [heq]; exact ⟨3, 2, by decide, by decide, by decide, by decide, by decide, rfl⟩
  exact ⟨h12, by norm_num, h32⟩

/-! ### 3. Erratum 3: Time-Doubling Anomaly in Propositions 3.1(2)(i) and 3.3(2) -/

private lemma prop3_extra_exp_ne_one :
    let τ₀ : ℍ := ModularGroup.ST2S⁻¹ • UpperHalfPlane.I
    let z₀ : Fin 2 → ℂ := (UpperHalfPlane.denom ModularGroup.ST2S τ₀) • ![(1 / 4 : ℂ), 3 / 8]
    cexp (-2 * π * I * (((-1 : ℤ) : ℂ) + 3) *
      ((ModularGroup.ST2S 1 0 : ℂ) * c2QuadForm z₀ /
        (2 * UpperHalfPlane.denom ModularGroup.ST2S τ₀))) ≠ 1 := by
  intro τ₀ z₀
  have hd : UpperHalfPlane.denom ModularGroup.ST2S τ₀ = (-1 + 2 * I) / 5 := denom_ST2S_inv_I
  have hQ : c2QuadForm z₀ = ((-1 + 2 * I) / 5) ^ 2 * (13 / 64) := by
    rw [show z₀ = (UpperHalfPlane.denom ModularGroup.ST2S τ₀) • ![(1 / 4 : ℂ), 3 / 8] from rfl,
      c2QuadForm_smul, hd, c2QuadForm_def]
    norm_num
  have harg :
      -2 * π * I * (((-1 : ℤ) : ℂ) + 3) *
        ((ModularGroup.ST2S 1 0 : ℂ) * c2QuadForm z₀ /
          (2 * UpperHalfPlane.denom ModularGroup.ST2S τ₀)) =
      (13 * π / 80 : ℂ) * (2 + I) := by
    rw [ModularGroup.ST2S_apply, hQ, hd]
    have hdne : ((-1 + 2 * I) / 5 : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; norm_num at this
    have hI2 : (I : ℂ) ^ 2 = -1 := by rw [sq, Complex.I_mul_I]
    push_cast
    field_simp [hdne]
    ring_nf
    rw [hI2]
    ring
  rw [harg]
  refine cexp_ne_one_of_re_ne_zero ?_
  have hre : ((13 * (π : ℂ) / 80) * (2 + I)).re = 13 * π / 40 := by
    have : (13 * (π : ℂ) / 80) * (2 + I) =
        ((13 * π / 40 : ℝ) : ℂ) + ((13 * π / 80 : ℝ) : ℂ) * I := by push_cast; ring
    rw [this]; simp
  rw [hre]; positivity

private lemma prop3_num_slash_ne_zero :
    let τ₀ : ℍ := ModularGroup.ST2S⁻¹ • UpperHalfPlane.I
    let z₀ : Fin 2 → ℂ := (UpperHalfPlane.denom ModularGroup.ST2S τ₀) • ![(1 / 4 : ℂ), 3 / 8]
    kacSlash 2 c2QuadForm ModularGroup.ST2S (c2WeylNumerator (-1) 1 2) τ₀ z₀ 0 ≠ 0 := by
  intro τ₀ z₀
  rw [ModularForm.kacSlash_apply]
  have hsmul : ModularGroup.ST2S • τ₀ = UpperHalfPlane.I := by simp [τ₀]
  have hz : (UpperHalfPlane.denom ModularGroup.ST2S τ₀)⁻¹ • z₀ = ![(1 / 4 : ℂ), 3 / 8] := by
    simp [z₀]
  rw [hsmul, hz, c2WeylNumerator_eq_kacTheta (by norm_num)]
  have hne0 := c2WeylNumerator_witness_ne_zero
  rw [c2WeylNumerator_eq_kacTheta (by norm_num), mul_zero, Complex.exp_zero, one_mul] at hne0
  have htoNat : 2 * ((-1 : ℤ) + 3).toNat = 4 := by decide
  rw [htoNat] at hne0 ⊢
  rw [mul_assoc]
  exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (Complex.exp_ne_zero _) hne0)

/-- Counterexample to printed Proposition 3.1(2)(i) (`paper:eqn:2025-1105c2`): the time-doubled
numerator $A'^{[-1]}_{1,2}(\tau, z, t) = A^{[-1]}_{1,2}(\tau, z, 2t)$ fails $ST^2S$-covariance
under `kacSlash 2 c2QuadForm` at $(\tau_0, z_0, 0)$ with $\tau_0 = (ST^2S)^{-1} \cdot i$ and
$z_0 = \mathrm{denom}(ST^2S, \tau_0) \cdot (1/4, 3/8)$. -/
theorem erratum_prop_3_1_time_doubling :
    let τ₀ : ℍ := ModularGroup.ST2S⁻¹ • UpperHalfPlane.I
    let z₀ : Fin 2 → ℂ := (UpperHalfPlane.denom ModularGroup.ST2S τ₀) • ![(1 / 4 : ℂ), 3 / 8]
    admissibleWeight (-1 : ℚ) 1 2 ∈ admissibleWeightSet 1 (-1 : ℚ) ∧
    kacSlash 2 c2QuadForm ModularGroup.ST2S (printedWeylNumeratorPrime (-1) 1 2) τ₀ z₀ 0 ≠
      (kacGaussSum 4 ^ 2 / (4 * (((-1 : ℤ) : ℂ) + 3) ^ 2)) *
        cexp (-π * I * ((1 : ℂ) ^ 2 + (2 : ℂ) ^ 2) / (8 * (((-1 : ℤ) : ℂ) + 3))) *
        ∑ k₁ ∈ (Finset.Ioo 0 4).filter (fun k : ℕ ↦ k % 2 = 1 % 2),
          ∑ k₂ ∈ (Finset.Ioo 0 4).filter (fun k : ℕ ↦ k % 2 = 2 % 2),
            cexp (-π * I * ((k₁ : ℂ) ^ 2 + (k₂ : ℂ) ^ 2) / (8 * (((-1 : ℤ) : ℂ) + 3))) *
              Complex.sin (π * (1 : ℂ) * (k₁ : ℂ) / (4 * (((-1 : ℤ) : ℂ) + 3))) *
              Complex.sin (π * (2 : ℂ) * (k₂ : ℂ) / (4 * (((-1 : ℤ) : ℂ) + 3))) *
              printedWeylNumeratorPrime (-1) k₁ k₂ τ₀ z₀ 0 := by
  intro τ₀ z₀
  refine ⟨by
    have h := (mem_admissibleWeightSet_one_iff (K := -1) (by norm_num)
      (admissibleWeight (-1 : ℚ) 1 2)).mpr
      ⟨1, 2, by decide, by decide, by decide, by decide, by decide, by norm_num⟩
    simpa using h, ?_⟩
  have hRHS :
      (kacGaussSum 4 ^ 2 / (4 * (((-1 : ℤ) : ℂ) + 3) ^ 2)) *
        cexp (-π * I * ((1 : ℂ) ^ 2 + (2 : ℂ) ^ 2) / (8 * (((-1 : ℤ) : ℂ) + 3))) *
        ∑ k₁ ∈ (Finset.Ioo 0 4).filter (fun k : ℕ ↦ k % 2 = 1 % 2),
          ∑ k₂ ∈ (Finset.Ioo 0 4).filter (fun k : ℕ ↦ k % 2 = 2 % 2),
            cexp (-π * I * ((k₁ : ℂ) ^ 2 + (k₂ : ℂ) ^ 2) / (8 * (((-1 : ℤ) : ℂ) + 3))) *
              Complex.sin (π * (1 : ℂ) * (k₁ : ℂ) / (4 * (((-1 : ℤ) : ℂ) + 3))) *
              Complex.sin (π * (2 : ℂ) * (k₂ : ℂ) / (4 * (((-1 : ℤ) : ℂ) + 3))) *
              printedWeylNumeratorPrime (-1) k₁ k₂ τ₀ z₀ 0 =
      kacSlash 2 c2QuadForm ModularGroup.ST2S (c2WeylNumerator (-1) 1 2) τ₀ z₀ 0 := by
    have hcov := c2WeylNumerator_kacSlash_ST2S (K := -1) (by norm_num) 1 2 τ₀ z₀ 0
    have htoNat : 2 * ((-1 : ℤ) + 3).toNat = 4 := by decide
    rw [htoNat] at hcov
    rw [hcov]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [printedWeylNumeratorPrime_apply, mul_zero]
  rw [hRHS]
  have hLHS :
      kacSlash 2 c2QuadForm ModularGroup.ST2S (printedWeylNumeratorPrime (-1) 1 2) τ₀ z₀ 0 =
        cexp (-2 * π * I * (((-1 : ℤ) : ℂ) + 3) *
          ((ModularGroup.ST2S 1 0 : ℂ) * c2QuadForm z₀ /
            (2 * UpperHalfPlane.denom ModularGroup.ST2S τ₀))) *
        kacSlash 2 c2QuadForm ModularGroup.ST2S (c2WeylNumerator (-1) 1 2) τ₀ z₀ 0 := by
    rw [ModularForm.kacSlash_apply, ModularForm.kacSlash_apply,
      printedWeylNumeratorPrime_eq_cexp_mul (by norm_num), zero_sub]
    have hexp :
        cexp (2 * π * I * (((-1 : ℤ) : ℂ) + 3) *
          -((ModularGroup.ST2S 1 0 : ℂ) * c2QuadForm z₀ /
            (2 * UpperHalfPlane.denom ModularGroup.ST2S τ₀))) =
        cexp (-2 * π * I * (((-1 : ℤ) : ℂ) + 3) *
          ((ModularGroup.ST2S 1 0 : ℂ) * c2QuadForm z₀ /
            (2 * UpperHalfPlane.denom ModularGroup.ST2S τ₀))) := by congr 1; ring
    rw [hexp]; ring
  rw [hLHS]
  intro heq
  exact prop3_extra_exp_ne_one
    (mul_right_cancel₀ prop3_num_slash_ne_zero (by rw [one_mul]; exact heq))

/-- Counterexample to printed Proposition 3.3(2) (`paper:prop:2025-1105d`): the time-doubled
character `printedAdmissibleChar (-1) 1 2` (`A'/R`) has nonzero denominator at `(τ₀, z₀, 0)` and
fails $ST^2S$-covariance under `kacSlash 0 c2QuadForm`. -/
theorem erratum_prop_3_3_time_doubling :
    let τ₀ : ℍ := ModularGroup.ST2S⁻¹ • UpperHalfPlane.I
    let z₀ : Fin 2 → ℂ := (UpperHalfPlane.denom ModularGroup.ST2S τ₀) • ![(1 / 4 : ℂ), 3 / 8]
    c2WeylDenominator τ₀ z₀ 0 ≠ 0 ∧
    kacSlash 0 c2QuadForm ModularGroup.ST2S (printedAdmissibleChar (-1) 1 2) τ₀ z₀ 0 ≠
      -(kacGaussSum 4 ^ 2 / (4 * (((-1 : ℤ) : ℂ) + 3) ^ 2)) *
        cexp (π * I / 3) *
        cexp (-π * I * ((1 : ℂ) ^ 2 + (2 : ℂ) ^ 2) / (8 * (((-1 : ℤ) : ℂ) + 3))) *
        ∑ k₁ ∈ (Finset.Ioo 0 4).filter (fun k : ℕ ↦ k % 2 = 1 % 2),
          ∑ k₂ ∈ (Finset.Ioo 0 4).filter (fun k : ℕ ↦ k % 2 = 2 % 2),
            cexp (-π * I * ((k₁ : ℂ) ^ 2 + (k₂ : ℂ) ^ 2) / (8 * (((-1 : ℤ) : ℂ) + 3))) *
              Complex.sin (π * (1 : ℂ) * (k₁ : ℂ) / (4 * (((-1 : ℤ) : ℂ) + 3))) *
              Complex.sin (π * (2 : ℂ) * (k₂ : ℂ) / (4 * (((-1 : ℤ) : ℂ) + 3))) *
              printedAdmissibleChar (-1) k₁ k₂ τ₀ z₀ 0 := by
  intro τ₀ z₀
  have hden_ne : c2WeylDenominator τ₀ z₀ 0 ≠ 0 := by
    have hS := c2WeylDenominator_kacSlash_ST2S τ₀ z₀ 0
    have hLHS_ne : kacSlash 2 c2QuadForm ModularGroup.ST2S c2WeylDenominator τ₀ z₀ 0 ≠ 0 := by
      rw [ModularForm.kacSlash_apply]
      have hsmul : ModularGroup.ST2S • τ₀ = UpperHalfPlane.I := by simp [τ₀]
      have hz : (UpperHalfPlane.denom ModularGroup.ST2S τ₀)⁻¹ • z₀ = ![(1 / 4 : ℂ), 3 / 8] := by
        simp [z₀]
      rw [hsmul, hz, c2WeylDenominator_eq_mumfordTheta]
      have hne := c2WeylDenominator_witness_14_38_ne_zero
      rw [c2WeylDenominator_eq_mumfordTheta, mul_zero, Complex.exp_zero] at hne
      refine mul_ne_zero (Complex.exp_ne_zero _) ?_
      have hne_eta : ModularForm.eta (UpperHalfPlane.I : ℂ) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (eta_ne_zero UpperHalfPlane.I.im_pos)
      have hne_prod :
          mumfordTheta 1 1 UpperHalfPlane.I (![(1 / 4 : ℂ), 3 / 8] 0) *
            mumfordTheta 1 1 UpperHalfPlane.I (![(1 / 4 : ℂ), 3 / 8] 1) *
            mumfordTheta 1 1 UpperHalfPlane.I
              (![(1 / 4 : ℂ), 3 / 8] 1 - ![(1 / 4 : ℂ), 3 / 8] 0) *
            mumfordTheta 1 1 UpperHalfPlane.I
              (![(1 / 4 : ℂ), 3 / 8] 0 + ![(1 / 4 : ℂ), 3 / 8] 1) ≠ 0 := by
        intro h0
        apply hne
        have hmul :
            (1 / ModularForm.eta (UpperHalfPlane.I : ℂ) ^ 2) *
              (mumfordTheta 1 1 UpperHalfPlane.I (![(1 / 4 : ℂ), 3 / 8] 0) *
                mumfordTheta 1 1 UpperHalfPlane.I (![(1 / 4 : ℂ), 3 / 8] 1) *
                mumfordTheta 1 1 UpperHalfPlane.I
                  (![(1 / 4 : ℂ), 3 / 8] 1 - ![(1 / 4 : ℂ), 3 / 8] 0) *
                mumfordTheta 1 1 UpperHalfPlane.I
                  (![(1 / 4 : ℂ), 3 / 8] 0 + ![(1 / 4 : ℂ), 3 / 8] 1)) = 0 := by
          rw [h0, mul_zero]
        simpa only [mul_assoc] using hmul
      have hrat_ne : cexp (6 * π * I * (0 - (ModularGroup.ST2S 1 0 : ℂ) * c2QuadForm z₀ /
          (2 * UpperHalfPlane.denom ModularGroup.ST2S τ₀))) /
          ModularForm.eta (UpperHalfPlane.I : ℂ) ^ 2 ≠ 0 :=
        div_ne_zero (Complex.exp_ne_zero _) hne_eta
      have := mul_ne_zero hrat_ne hne_prod
      simpa only [mul_assoc] using this
    intro h0
    rw [h0, mul_zero] at hS
    exact hLHS_ne hS
  refine ⟨hden_ne, ?_⟩
  have hRHS :
      -(kacGaussSum 4 ^ 2 / (4 * (((-1 : ℤ) : ℂ) + 3) ^ 2)) *
        cexp (π * I / 3) *
        cexp (-π * I * ((1 : ℂ) ^ 2 + (2 : ℂ) ^ 2) / (8 * (((-1 : ℤ) : ℂ) + 3))) *
        ∑ k₁ ∈ (Finset.Ioo 0 4).filter (fun k : ℕ ↦ k % 2 = 1 % 2),
          ∑ k₂ ∈ (Finset.Ioo 0 4).filter (fun k : ℕ ↦ k % 2 = 2 % 2),
            cexp (-π * I * ((k₁ : ℂ) ^ 2 + (k₂ : ℂ) ^ 2) / (8 * (((-1 : ℤ) : ℂ) + 3))) *
              Complex.sin (π * (1 : ℂ) * (k₁ : ℂ) / (4 * (((-1 : ℤ) : ℂ) + 3))) *
              Complex.sin (π * (2 : ℂ) * (k₂ : ℂ) / (4 * (((-1 : ℤ) : ℂ) + 3))) *
              printedAdmissibleChar (-1) k₁ k₂ τ₀ z₀ 0 =
      kacSlash 0 c2QuadForm ModularGroup.ST2S (c2AdmissibleChar (-1) 1 2) τ₀ z₀ 0 := by
    have hcov := c2AdmissibleChar_kacSlash_ST2S (K := -1) (by norm_num) 1 2 τ₀ z₀ 0
    have htoNat : 2 * ((-1 : ℤ) + 3).toNat = 4 := by decide
    rw [htoNat] at hcov
    rw [hcov]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [printedAdmissibleChar_eq_cexp_mul_c2AdmissibleChar (by norm_num), mul_zero,
      Complex.exp_zero, one_mul]
  rw [hRHS]
  have hLHS :
      kacSlash 0 c2QuadForm ModularGroup.ST2S (printedAdmissibleChar (-1) 1 2) τ₀ z₀ 0 =
        cexp (-2 * π * I * (((-1 : ℤ) : ℂ) + 3) *
          ((ModularGroup.ST2S 1 0 : ℂ) * c2QuadForm z₀ /
            (2 * UpperHalfPlane.denom ModularGroup.ST2S τ₀))) *
        kacSlash 0 c2QuadForm ModularGroup.ST2S (c2AdmissibleChar (-1) 1 2) τ₀ z₀ 0 := by
    rw [ModularForm.kacSlash_apply, ModularForm.kacSlash_apply,
      printedAdmissibleChar_eq_cexp_mul_c2AdmissibleChar (K := -1) (by norm_num), zero_sub]
    have hexp :
        cexp (2 * π * I * (((-1 : ℤ) : ℂ) + 3) *
          -((ModularGroup.ST2S 1 0 : ℂ) * c2QuadForm z₀ /
            (2 * UpperHalfPlane.denom ModularGroup.ST2S τ₀))) =
        cexp (-2 * π * I * (((-1 : ℤ) : ℂ) + 3) *
          ((ModularGroup.ST2S 1 0 : ℂ) * c2QuadForm z₀ /
            (2 * UpperHalfPlane.denom ModularGroup.ST2S τ₀))) := by congr 1; ring
    rw [hexp]; ring
  rw [hLHS]
  intro heq
  have hcov_ne :
      kacSlash 0 c2QuadForm ModularGroup.ST2S (c2AdmissibleChar (-1) 1 2) τ₀ z₀ 0 ≠ 0 := by
    have hdiv := kacSlash_div 2 2 c2QuadForm ModularGroup.ST2S
      (c2WeylNumerator (-1) 1 2) c2WeylDenominator
    rw [sub_self] at hdiv
    have hfun : c2AdmissibleChar (-1) 1 2 = c2WeylNumerator (-1) 1 2 / c2WeylDenominator := by
      ext τ' z' t'; exact c2AdmissibleChar_apply (-1) 1 2 τ' z' t'
    have hq : kacSlash 0 c2QuadForm ModularGroup.ST2S (c2AdmissibleChar (-1) 1 2) τ₀ z₀ 0 =
        kacSlash 2 c2QuadForm ModularGroup.ST2S (c2WeylNumerator (-1) 1 2) τ₀ z₀ 0 /
          kacSlash 2 c2QuadForm ModularGroup.ST2S c2WeylDenominator τ₀ z₀ 0 := by
      rw [hfun, hdiv]; rfl
    rw [hq, c2WeylDenominator_kacSlash_ST2S]
    exact div_ne_zero prop3_num_slash_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hden_ne)
  exact prop3_extra_exp_ne_one (mul_right_cancel₀ hcov_ne (by rw [one_mul]; exact heq))

/-! ### 4. Erratum 4: Sign of the Weyl–Kac Denominator in Proposition 3.2(1) -/

/-- Counterexample to the printed sign of Proposition 3.2(1) (`eqn:2025-727a1`): at
$(\tau, z, t) = (i, (1/4, 1/2), 0)$, `c2WeylDenominator` is nonzero and equals the negative of
the printed formula with $\vartheta_{11}(\tau, z_1 - z_2)$. -/
theorem erratum_prop_3_2_denominator_sign :
    let z : Fin 2 → ℂ := ![1 / 4, 1 / 2]
    c2WeylDenominator UpperHalfPlane.I z 0 ≠
      (cexp (6 * π * I * 0) / ModularForm.eta (UpperHalfPlane.I : ℂ) ^ 2) *
        mumfordTheta 1 1 UpperHalfPlane.I (z 0) *
        mumfordTheta 1 1 UpperHalfPlane.I (z 1) *
        mumfordTheta 1 1 UpperHalfPlane.I (z 0 - z 1) *
        mumfordTheta 1 1 UpperHalfPlane.I (z 0 + z 1) := by
  intro z h
  have hneg := c2WeylDenominator_eq_neg_printed UpperHalfPlane.I z 0
  have h0 : c2WeylDenominator UpperHalfPlane.I z 0 = 0 := by linear_combination (h + hneg) / 2
  exact c2WeylDenominator_ne_zero_witness h0

/-! ### 5. Erratum 5: Time-Factor Anomaly in Section 4 and Proposition 5.4 -/

/-- Counterexample to printed Proposition 5.4(2) (`prop:2025-727c`) under the $C_2$ quadratic
form $Q(z) = |z \alpha_2|^2 = 2 z^2$: the printed minimal QHR denominators carrying $e^{4\pi i t}$
fail $ST^2S$-covariance at $(\tau_0, z_0, 0)$ with $\tau_0 = (ST^2S)^{-1} \cdot i$ and
$z_0 = \mathrm{denom}(ST^2S, \tau_0) / 4$. -/
theorem erratum_prop_5_4_printed_t_factor :
    let τ₀ : ℍ := ModularGroup.ST2S⁻¹ • UpperHalfPlane.I
    let z₀ : ℂ := UpperHalfPlane.denom ModularGroup.ST2S τ₀ * (1 / 4)
    c2MinPrintedQHRDenomPlus τ₀ z₀ 0 ≠ 0 ∧
    c2MinPrintedQHRDenomMinus τ₀ z₀ 0 ≠ 0 ∧
    kacSlash 2 (fun w : ℂ ↦ 2 * w ^ 2) ModularGroup.ST2S c2MinPrintedQHRDenomPlus τ₀ z₀ 0 ≠
      -c2MinPrintedQHRDenomPlus τ₀ z₀ 0 ∧
    kacSlash 2 (fun w : ℂ ↦ 2 * w ^ 2) ModularGroup.ST2S c2MinPrintedQHRDenomMinus τ₀ z₀ 0 ≠
      I * c2MinPrintedQHRDenomMinus τ₀ z₀ 0 := by
  intro τ₀ z₀
  have hsmul : ModularGroup.ST2S • τ₀ = UpperHalfPlane.I := by simp [τ₀]
  have hz : (UpperHalfPlane.denom ModularGroup.ST2S τ₀)⁻¹ • z₀ = 1 / 4 := by
    simp [z₀, smul_eq_mul]
  have hrelP : ∀ τ z t, c2MinPrintedQHRDenomPlus τ z t =
      cexp (-π * I * t) * c2MinQHRDenomPlus τ z t := by
    intro τ z t
    rw [c2MinPrintedQHRDenomPlus_eq, c2MinQHRDenomPlus_eq]
    have h1 : cexp (4 * π * I * t) = cexp (-π * I * t) * cexp (5 * π * I * t) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [h1]; ring
  have hrelM : ∀ τ z t, c2MinPrintedQHRDenomMinus τ z t =
      cexp (-π * I * t) * c2MinQHRDenomMinus τ z t := by
    intro τ z t
    rw [c2MinPrintedQHRDenomMinus_eq, c2MinQHRDenomMinus_eq]
    have h1 : cexp (4 * π * I * t) = cexp (-π * I * t) * cexp (5 * π * I * t) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [h1]; ring
  have hcovP_ne : c2MinQHRDenomPlus τ₀ z₀ 0 ≠ 0 := by
    have hS := c2MinQHRDenomPlus_kacSlash_ST2S τ₀ z₀ 0
    have hne :
        kacSlash 2 (fun w : ℂ ↦ 2 * w ^ 2) ModularGroup.ST2S c2MinQHRDenomPlus τ₀ z₀ 0 ≠ 0 := by
      rw [ModularForm.kacSlash_apply, hsmul, hz, c2MinQHRDenomPlus_eq]
      have hw := c2MinQHRDenomPlus_ne_zero_witness
      rw [c2MinQHRDenomPlus_eq, mul_zero, Complex.exp_zero, one_mul] at hw
      exact mul_ne_zero (Complex.exp_ne_zero _)
        (by rw [mul_assoc]; exact mul_ne_zero (Complex.exp_ne_zero _) hw)
    intro h0
    rw [h0, neg_zero] at hS
    exact hne hS
  have hcovM_ne : c2MinQHRDenomMinus τ₀ z₀ 0 ≠ 0 := by
    have hS := c2MinQHRDenomMinus_kacSlash_ST2S τ₀ z₀ 0
    have hne :
        kacSlash 2 (fun w : ℂ ↦ 2 * w ^ 2) ModularGroup.ST2S c2MinQHRDenomMinus τ₀ z₀ 0 ≠ 0 := by
      rw [ModularForm.kacSlash_apply, hsmul, hz, c2MinQHRDenomMinus_eq]
      have hw := c2MinQHRDenomMinus_ne_zero_witness
      rw [c2MinQHRDenomMinus_eq, mul_zero, Complex.exp_zero, one_mul] at hw
      exact mul_ne_zero (Complex.exp_ne_zero _)
        (by rw [mul_assoc]; exact mul_ne_zero (Complex.exp_ne_zero _) hw)
    intro h0
    rw [h0, mul_zero] at hS
    exact hne hS
  have hp0 : c2MinPrintedQHRDenomPlus τ₀ z₀ 0 = c2MinQHRDenomPlus τ₀ z₀ 0 := by
    rw [hrelP, mul_zero, Complex.exp_zero, one_mul]
  have hm0 : c2MinPrintedQHRDenomMinus τ₀ z₀ 0 = c2MinQHRDenomMinus τ₀ z₀ 0 := by
    rw [hrelM, mul_zero, Complex.exp_zero, one_mul]
  have hexp_ne :
      cexp (π * I * ((ModularGroup.ST2S 1 0 : ℂ) * (2 * z₀ ^ 2) /
        (2 * UpperHalfPlane.denom ModularGroup.ST2S τ₀))) ≠ 1 := by
    have hd : UpperHalfPlane.denom ModularGroup.ST2S τ₀ = (-1 + 2 * I) / 5 := denom_ST2S_inv_I
    have harg :
        π * I * ((ModularGroup.ST2S 1 0 : ℂ) * (2 * z₀ ^ 2) /
          (2 * UpperHalfPlane.denom ModularGroup.ST2S τ₀)) =
        -(π / 40 : ℂ) * (2 + I) := by
      rw [ModularGroup.ST2S_apply,
        show z₀ = UpperHalfPlane.denom ModularGroup.ST2S τ₀ * (1 / 4) from rfl, hd]
      have hdne : ((-1 + 2 * I) / 5 : ℂ) ≠ 0 := by
        intro h; have := congrArg Complex.re h; norm_num at this
      have hI2 : (I : ℂ) ^ 2 = -1 := by rw [sq, Complex.I_mul_I]
      push_cast
      field_simp [hdne]
      ring_nf
      rw [hI2]
      ring
    rw [harg]
    refine cexp_ne_one_of_re_ne_zero ?_
    have hre : (-(π / 40 : ℂ) * (2 + I)).re = -(π / 20) := by
      have : -(π / 40 : ℂ) * (2 + I) =
          ((-(π / 20) : ℝ) : ℂ) + ((-(π / 40) : ℝ) : ℂ) * I := by push_cast; ring
      rw [this]; simp
    rw [hre]
    linarith [Real.pi_pos]
  refine ⟨hp0 ▸ hcovP_ne, hm0 ▸ hcovM_ne, ?_, ?_⟩
  · intro heq
    have hL :
        kacSlash 2 (fun w : ℂ ↦ 2 * w ^ 2) ModularGroup.ST2S c2MinPrintedQHRDenomPlus τ₀ z₀ 0 =
        cexp (π * I * ((ModularGroup.ST2S 1 0 : ℂ) * (2 * z₀ ^ 2) /
          (2 * UpperHalfPlane.denom ModularGroup.ST2S τ₀))) * (-c2MinQHRDenomPlus τ₀ z₀ 0) := by
      rw [← c2MinQHRDenomPlus_kacSlash_ST2S, ModularForm.kacSlash_apply,
        ModularForm.kacSlash_apply, hrelP, zero_sub]
      have harg :
          -π * I * -((ModularGroup.ST2S 1 0 : ℂ) * (2 * z₀ ^ 2) /
            (2 * UpperHalfPlane.denom ModularGroup.ST2S τ₀)) =
          π * I * ((ModularGroup.ST2S 1 0 : ℂ) * (2 * z₀ ^ 2) /
            (2 * UpperHalfPlane.denom ModularGroup.ST2S τ₀)) := by ring
      rw [harg]; ring
    rw [hL, hp0] at heq
    exact hexp_ne (mul_right_cancel₀ (neg_ne_zero.mpr hcovP_ne) (by rw [one_mul]; exact heq))
  · intro heq
    have hL :
        kacSlash 2 (fun w : ℂ ↦ 2 * w ^ 2) ModularGroup.ST2S c2MinPrintedQHRDenomMinus τ₀ z₀ 0 =
        cexp (π * I * ((ModularGroup.ST2S 1 0 : ℂ) * (2 * z₀ ^ 2) /
          (2 * UpperHalfPlane.denom ModularGroup.ST2S τ₀))) * (I * c2MinQHRDenomMinus τ₀ z₀ 0) := by
      rw [← c2MinQHRDenomMinus_kacSlash_ST2S, ModularForm.kacSlash_apply,
        ModularForm.kacSlash_apply, hrelM, zero_sub]
      have harg :
          -π * I * -((ModularGroup.ST2S 1 0 : ℂ) * (2 * z₀ ^ 2) /
            (2 * UpperHalfPlane.denom ModularGroup.ST2S τ₀)) =
          π * I * ((ModularGroup.ST2S 1 0 : ℂ) * (2 * z₀ ^ 2) /
            (2 * UpperHalfPlane.denom ModularGroup.ST2S τ₀)) := by ring
      rw [harg]; ring
    rw [hL, hm0] at heq
    exact hexp_ne (mul_right_cancel₀ (mul_ne_zero Complex.I_ne_zero hcovM_ne)
      (by rw [one_mul]; exact heq))

end Papers.arxiv_2512_10556

end
