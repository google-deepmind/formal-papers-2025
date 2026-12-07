module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "The Tribonacci constant
   and finite automata", arXiv:2510.10834 (v2), https://arxiv.org/abs/2510.10834v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Equidistribution.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Papers.arxiv_2510_10834.BinetResidual

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree-12 Polynomial for $\alpha / |\alpha|$, Kronecker Density, and Sign Alternation

This module formalizes the algebraic-irrationality and Kronecker-density half of Section 4
("The main theorem", lines 226–264) of Jeffrey Shallit,
*The Tribonacci constant and finite automata* (`arXiv:2510.10834v2`), using the canonical
equidistribution theorem `Real.isEquidistributedModOne_nat_mul_add_iff` from
`PaperLib.NumberTheory.Equidistribution.Polynomial`:

1. **Degree-$12$ polynomial for $\alpha / |\alpha|$ and irrationality of $\zeta / (2\pi)$**
   (`alphaUnit`, `alphaUnit_poly_twelve`, `alphaUnit_pow_ne_one`, `gammaAngle`, `zetaAngle`,
   `irrational_zetaAngle_div_two_pi`, `rat_linear_independent_zetaAngle_two_pi`).
2. **One-dimensional Kronecker density** (`kronecker_fract_mem_Ioo`), deduced directly from Weyl
   equidistribution (`Real.isEquidistributedModOne_nat_mul_add_iff`).
3. **Case 1 / Case 2 sign alternation of $c(T_m)$ and $c(T_{m+d})$** (`tribResidual_eq_cos`,
   `phaseAngle`, `phaseAngle_mem_Ico`, `phaseAngle_ne_zero`, `phaseAngle_ne_pi_div_two`,
   `phaseAngle_ne_three_pi_div_two`, `cSeq_tribonacci_eq_one_iff_phaseAngle`,
   `cSeq_tribonacci_eq_two_iff_phaseAngle`, `exists_cSeq_tribonacci_one_two_of_case1`,
   `exists_cSeq_tribonacci_two_one_of_case2`, `exists_cSeq_tribonacci_ne_add`,
   `infinite_cSeq_tribonacci_ne_add`, `exists_cSeq_tribonacci_ne`,
   `exists_cNatSeq_tribonacci_ne`), together with counterexamples
   (`erratum_case1_literal_false`, `erratum_case1_gamma_interval_false`,
   `erratum_case2_literal_false`, `erratum_case2_gamma_interval_false`) to the imprecise Case 1
   and Case 2 target intervals on `trib2.tex:243–256`.

## Source correspondence

* `trib2.tex`, Section 4 (lines 226–264, `arXiv:2510.10834v2`).
-/

public section

namespace Papers.arxiv_2510_10834

open Filter Topology

/-! ### 1. Degree-$12$ Polynomial and Irrationality of $\zeta / (2\pi)$ -/

/-- The unit-modulus complex ratio $\alpha / |\alpha|$. -/
noncomputable def alphaUnit : ℂ := alpha / (‖alpha‖ : ℂ)

theorem alphaUnit_def : alphaUnit = alpha / (‖alpha‖ : ℂ) := by rfl

/-- $\|\alpha / |\alpha|\| = 1$. -/
@[simp]
theorem norm_alphaUnit : ‖alphaUnit‖ = 1 := by
  rw [alphaUnit_def, norm_div, Complex.norm_real, Real.norm_of_nonneg norm_alpha_pos.le,
    div_self norm_alpha_pos.ne']

/-- Square identity $(\alpha / |\alpha|)^2 = \alpha / \beta$. -/
theorem alphaUnit_sq : alphaUnit ^ 2 = alpha / beta := by
  rw [alphaUnit_def]
  have hnorm_sq : ((‖alpha‖ : ℂ) ^ 2) = alpha * beta := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, normSq_alpha, alpha_mul_beta]
  rw [div_pow, hnorm_sq]
  have ha : alpha ≠ 0 := alpha_ne_zero
  have hb : beta ≠ 0 := beta_ne_zero
  field_simp

/-- Alternative square identity $(\alpha / |\alpha|)^2 = \psi \alpha^2$. -/
theorem alphaUnit_sq_eq_psi_mul_alpha_sq : alphaUnit ^ 2 = (psi : ℂ) * alpha ^ 2 := by
  rw [alphaUnit_sq]
  have hb : beta ≠ 0 := beta_ne_zero
  rw [div_eq_iff hb]
  linear_combination -alpha * psi_mul_alpha_mul_beta

private lemma alphaUnit_sq_add_beta_div_alpha :
    alphaUnit ^ 2 + beta / alpha = -(((psi : ℂ) - 1) ^ 2) := by
  rw [alphaUnit_sq]
  have ha : alpha ≠ 0 := alpha_ne_zero
  have hb : beta ≠ 0 := beta_ne_zero
  have hsum : alpha + beta = 1 - (psi : ℂ) := alpha_add_beta
  have hprod : alpha * beta = (psi : ℂ) ^ 2 - (psi : ℂ) - 1 := by
    rw [alpha_mul_beta]
    push_cast
    rfl
  have hcub : (psi : ℂ) ^ 3 - (psi : ℂ) ^ 2 - (psi : ℂ) - 1 = 0 := by
    exact_mod_cast psi_cubed_sub
  rw [div_add_div _ _ hb ha, div_eq_iff (mul_ne_zero hb ha)]
  linear_combination
    (alpha + beta + (1 - (psi : ℂ))) * hsum +
      (((psi : ℂ) - 1) ^ 2 - 2) * hprod +
      ((psi : ℂ) - 2) * hcub

/-- The unit ratio $X = \alpha / |\alpha|$ satisfies the reciprocal degree-$12$ polynomial equation
$X^{12} + 4 X^{10} + 11 X^8 + 12 X^6 + 11 X^4 + 4 X^2 + 1 = 0$ (line 236 of `trib2.tex`). -/
theorem alphaUnit_poly_twelve :
    alphaUnit ^ 12 + 4 * alphaUnit ^ 10 + 11 * alphaUnit ^ 8 + 12 * alphaUnit ^ 6 +
      11 * alphaUnit ^ 4 + 4 * alphaUnit ^ 2 + 1 = 0 := by
  let u : ℂ := alphaUnit ^ 2
  let v : ℂ := beta / alpha
  let t : ℂ := (psi : ℂ) - 1
  have hw : u + v = -t ^ 2 := alphaUnit_sq_add_beta_div_alpha
  have h3 : t ^ 3 + 2 * t ^ 2 - 2 = 0 := by
    change ((psi : ℂ) - 1) ^ 3 + 2 * ((psi : ℂ) - 1) ^ 2 - 2 = 0
    exact_mod_cast psi_sub_one_cubed
  have hw_cub : (u + v) ^ 3 + 4 * (u + v) ^ 2 + 8 * (u + v) + 4 = 0 := by
    rw [hw]
    linear_combination -(t ^ 3 - 2 * t ^ 2 + 2) * h3
  have huv : u ^ 2 + 1 = u ^ 2 + u * v := by
    have hprod : u * v = 1 := by
      dsimp [u, v]
      rw [alphaUnit_sq, div_mul_div_cancel₀ beta_ne_zero, div_self alpha_ne_zero]
    rw [hprod]
  calc
    alphaUnit ^ 12 + 4 * alphaUnit ^ 10 + 11 * alphaUnit ^ 8 + 12 * alphaUnit ^ 6 +
        11 * alphaUnit ^ 4 + 4 * alphaUnit ^ 2 + 1 =
        (u ^ 2 + 1) ^ 3 + 4 * u * (u ^ 2 + 1) ^ 2 + 8 * u ^ 2 * (u ^ 2 + 1) + 4 * u ^ 3 := by
      dsimp [u]
      ring
    _ = (u ^ 2 + u * v) ^ 3 + 4 * u * (u ^ 2 + u * v) ^ 2 +
          8 * u ^ 2 * (u ^ 2 + u * v) + 4 * u ^ 3 := by
      rw [huv]
    _ = u ^ 3 * ((u + v) ^ 3 + 4 * (u + v) ^ 2 + 8 * (u + v) + 4) := by ring
    _ = 0 := by rw [hw_cub, mul_zero]

/-- The unit ratio $\alpha / |\alpha|$ is not a root of unity:
$(\alpha / |\alpha|)^n \ne 1$ for all $n \ge 1$. -/
theorem alphaUnit_pow_ne_one {n : ℕ} (hn : 1 ≤ n) : alphaUnit ^ n ≠ 1 := by
  intro h1
  have hsq : (alphaUnit ^ 2) ^ n = 1 := by
    rw [pow_right_comm, h1, one_pow]
  rw [alphaUnit_sq, div_pow] at hsq
  have hbn : beta ^ n ≠ 0 := pow_ne_zero n beta_ne_zero
  have hab : alpha ^ n = beta ^ n := (div_eq_one_iff_eq hbn).mp hsq
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp only [pow_one] at hab
    exact alpha_ne_beta hab
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hk : 1 ≤ k := by omega
    have hdiv := psi_mul_tribonacci_sub_succ_eq_div k
    rw [hab, sub_self, zero_div] at hdiv
    have hre := congrArg Complex.re hdiv
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, Complex.zero_re] at hre
    rw [psi_mul_tribonacci_sub_succ k] at hre
    exact tribResidual_ne_zero hk hre

/-- The phase angle $\gamma = \arg(c_2(\psi - \alpha))$. -/
noncomputable def gammaAngle : ℝ := Complex.arg (c2 * ((psi : ℂ) - alpha))

theorem gammaAngle_def : gammaAngle = Complex.arg (c2 * ((psi : ℂ) - alpha)) := by rfl

/-- The phase angle $\zeta = \arg \alpha$. -/
noncomputable def zetaAngle : ℝ := Complex.arg alpha

theorem zetaAngle_def : zetaAngle = Complex.arg alpha := by rfl

/-- Exponential polar form $\alpha / |\alpha| = e^{i \zeta}$. -/
theorem alphaUnit_eq_exp_zetaAngle :
    alphaUnit = Complex.exp ((zetaAngle : ℂ) * Complex.I) := by
  rw [alphaUnit_def, zetaAngle_def]
  have hpolar := Complex.norm_mul_exp_arg_mul_I alpha
  have hnorm : (‖alpha‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr norm_alpha_pos.ne'
  rw [div_eq_iff hnorm, mul_comm]
  exact hpolar.symm

/-- The normalized angle $\zeta / (2\pi)$ is irrational. -/
theorem irrational_zetaAngle_div_two_pi : Irrational (zetaAngle / (2 * Real.pi)) := by
  rw [irrational_iff_ne_rational]
  intro a b hb hrat
  have hb_abs_pos : 1 ≤ b.natAbs := Int.natAbs_pos.mpr hb
  have hpow : alphaUnit ^ b.natAbs = 1 := by
    rw [alphaUnit_eq_exp_zetaAngle, ← Complex.exp_nat_mul]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hb_real : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
    have hangle : (b : ℝ) * zetaAngle = (a : ℝ) * (2 * Real.pi) := by
      have := (div_eq_div_iff h2pi hb_real).mp hrat
      linarith
    rcases Int.natAbs_eq b with hb_eq | hb_eq
    · have hcast : (b : ℝ) = (b.natAbs : ℝ) := by
        have := congrArg (Int.cast : ℤ → ℝ) hb_eq
        simpa using this
      have hnat : (b.natAbs : ℝ) * zetaAngle = (a : ℝ) * (2 * Real.pi) := by
        rw [← hcast, hangle]
      have hnat_c : (b.natAbs : ℂ) * (zetaAngle : ℂ) = (a : ℂ) * (2 * Real.pi) := by
        exact_mod_cast hnat
      have hexp :
          (b.natAbs : ℂ) * ((zetaAngle : ℂ) * Complex.I) =
            (a : ℂ) * (2 * Real.pi * Complex.I) := by
        linear_combination Complex.I * hnat_c
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    · have hcast : (b : ℝ) = -(b.natAbs : ℝ) := by
        have := congrArg (Int.cast : ℤ → ℝ) hb_eq
        simpa using this
      have hnat : (b.natAbs : ℝ) * zetaAngle = ((-a : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [hcast] at hangle
        rw [Int.cast_neg]
        linarith
      have hnat_c : (b.natAbs : ℂ) * (zetaAngle : ℂ) = ((-a : ℤ) : ℂ) * (2 * Real.pi) := by
        exact_mod_cast hnat
      have hexp :
          (b.natAbs : ℂ) * ((zetaAngle : ℂ) * Complex.I) =
            ((-a : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        linear_combination Complex.I * hnat_c
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  exact alphaUnit_pow_ne_one hb_abs_pos hpow

/-- The angles $\zeta = \arg \alpha$ and $2\pi$ are linearly independent over $\mathbb{Q}$. -/
theorem rat_linear_independent_zetaAngle_two_pi {p q : ℚ}
    (h : (p : ℝ) * zetaAngle + (q : ℝ) * (2 * Real.pi) = 0) :
    p = 0 ∧ q = 0 := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  by_cases hp : p = 0
  · refine ⟨hp, ?_⟩
    rw [hp, Rat.cast_zero, zero_mul, zero_add, mul_eq_zero] at h
    rcases h with hq | hpi
    · exact Rat.cast_eq_zero.mp hq
    · exact absurd hpi h2pi
  · exfalso
    have hp_real : (p : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hp
    have hrat : zetaAngle / (2 * Real.pi) = ((-q / p : ℚ) : ℝ) := by
      push_cast
      rw [div_eq_div_iff h2pi hp_real]
      linarith
    exact irrational_zetaAngle_div_two_pi.ne_rat (-q / p) hrat

/-! ### 2. 1D Kronecker Density Theorem (via Shared Weyl Equidistribution) -/

/-- **One-dimensional inhomogeneous Kronecker density theorem**:
For any irrational $\theta \in \mathbb{R}$, any shift $\gamma_0 \in \mathbb{R}$, any subinterval
$(a, b) \subseteq [0, 1]$ with $a < b$, and any threshold $N \in \mathbb{N}$, there exists
$m \ge N$ such that $\{\gamma_0 + m \theta\} \in (a, b)$, deduced directly from
`Real.isEquidistributedModOne_nat_mul_add_iff`. -/
theorem kronecker_fract_mem_Ioo {θ : ℝ} (hθ : Irrational θ) (γ₀ : ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (N : ℕ) :
    ∃ m ≥ N, Int.fract (γ₀ + (m : ℝ) * θ) ∈ Set.Ioo a b := by
  let a' : ℝ := (2 * a + b) / 3
  let b' : ℝ := (a + 2 * b) / 3
  have ha' : 0 ≤ a' := by dsimp [a']; linarith
  have hab' : a' < b' := by dsimp [a', b']; linarith
  have hb' : b' ≤ 1 := by dsimp [b']; linarith
  have heq : Real.IsEquidistributedModOne (fun k : ℕ ↦ ((k + N : ℕ) : ℝ) * θ + γ₀) :=
    ((Real.isEquidistributedModOne_nat_mul_add_iff θ γ₀).mpr hθ).shift N
  have htend := (Real.isEquidistributedModOne_iff _).mp heq a' b' ha' hab' hb'
  have hev : ∀ᶠ M : ℕ in atTop,
      0 < ((((Finset.Icc 1 M).filter fun k ↦
        a' ≤ Int.fract (((k + N : ℕ) : ℝ) * θ + γ₀) ∧
          Int.fract (((k + N : ℕ) : ℝ) * θ + γ₀) ≤ b').card : ℝ) / (M : ℝ)) :=
    htend.eventually (Ioi_mem_nhds (sub_pos.mpr hab'))
  obtain ⟨M, hM⟩ := hev.exists
  have hcard_pos : 0 < ((Finset.Icc 1 M).filter fun k ↦
      a' ≤ Int.fract (((k + N : ℕ) : ℝ) * θ + γ₀) ∧
        Int.fract (((k + N : ℕ) : ℝ) * θ + γ₀) ≤ b').card := by
    by_contra h0
    have hcard0 : ((Finset.Icc 1 M).filter fun k ↦
        a' ≤ Int.fract (((k + N : ℕ) : ℝ) * θ + γ₀) ∧
          Int.fract (((k + N : ℕ) : ℝ) * θ + γ₀) ≤ b').card = 0 := by omega
    rw [hcard0, Nat.cast_zero, zero_div] at hM
    exact lt_irrefl 0 hM
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hcard_pos
  rw [Finset.mem_filter] at hk
  refine ⟨k + N, Nat.le_add_left N k, ?_⟩
  have hcomm : γ₀ + ((k + N : ℕ) : ℝ) * θ = ((k + N : ℕ) : ℝ) * θ + γ₀ := add_comm _ _
  rw [hcomm]
  exact ⟨lt_of_lt_of_le (by dsimp [a']; linarith) hk.2.1,
    lt_of_le_of_lt hk.2.2 (by dsimp [b']; linarith)⟩

/-! ### 3. Polar Cosine Form and Case 1 & Case 2 Sign Alternation -/

/-- Polar cosine form of the Binet residual:
$2 \mathrm{Re}(c_2(\psi - \alpha)\alpha^n) =
  2 \|c_2(\psi - \alpha)\| \|\alpha\|^n \cos(\gamma + n \zeta)$. -/
theorem tribResidual_eq_cos (n : ℕ) :
    tribResidual n =
      2 * ‖c2 * ((psi : ℂ) - alpha)‖ * ‖alpha‖ ^ n *
        Real.cos (gammaAngle + (n : ℝ) * zetaAngle) := by
  rw [tribResidual_def, gammaAngle_def, zetaAngle_def]
  let w : ℂ := c2 * ((psi : ℂ) - alpha)
  have hw := (Complex.norm_mul_exp_arg_mul_I w).symm
  have ha := (Complex.norm_mul_exp_arg_mul_I alpha).symm
  have hprod :
      w * alpha ^ n =
        ((‖w‖ * ‖alpha‖ ^ n : ℝ) : ℂ) *
          Complex.exp (((Complex.arg w + (n : ℝ) * Complex.arg alpha : ℝ) : ℂ) * Complex.I) := by
    calc
      w * alpha ^ n =
          ((‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I)) *
            ((‖alpha‖ : ℂ) * Complex.exp ((Complex.arg alpha : ℂ) * Complex.I)) ^ n := by
        rw [← hw, ← ha]
      _ = ((‖w‖ : ℂ) * (‖alpha‖ : ℂ) ^ n) *
            (Complex.exp ((Complex.arg w : ℂ) * Complex.I) *
              Complex.exp ((n : ℂ) * ((Complex.arg alpha : ℂ) * Complex.I))) := by
        rw [mul_pow, ← Complex.exp_nat_mul]
        ring
      _ = ((‖w‖ * ‖alpha‖ ^ n : ℝ) : ℂ) *
            Complex.exp (((Complex.arg w + (n : ℝ) * Complex.arg alpha : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        push_cast
        ring_nf
  have hre := congrArg Complex.re hprod
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at hre
  rw [hre]
  ring

/-- For $n \ge 5$, $c(T_n) = 1 \iff \cos(\gamma + n \zeta) > 0$. -/
theorem cSeq_tribonacci_eq_one_iff_cos_pos {n : ℕ} (hn : 5 ≤ n) :
    cSeq (tribonacci n) = 1 ↔ 0 < Real.cos (gammaAngle + (n : ℝ) * zetaAngle) := by
  rw [cSeq_tribonacci_eq_one_iff hn, tribResidual_eq_cos]
  have hpos : 0 < 2 * ‖c2 * ((psi : ℂ) - alpha)‖ * ‖alpha‖ ^ n :=
    mul_pos (mul_pos zero_lt_two norm_c2_mul_psi_sub_alpha_pos) (pow_pos norm_alpha_pos n)
  exact mul_pos_iff_of_pos_left hpos

/-- For $n \ge 5$, $c(T_n) = 2 \iff \cos(\gamma + n \zeta) < 0$. -/
theorem cSeq_tribonacci_eq_two_iff_cos_lt_zero {n : ℕ} (hn : 5 ≤ n) :
    cSeq (tribonacci n) = 2 ↔ Real.cos (gammaAngle + (n : ℝ) * zetaAngle) < 0 := by
  rw [cSeq_tribonacci_eq_two_iff hn, tribResidual_eq_cos]
  have hpos : 0 < 2 * ‖c2 * ((psi : ℂ) - alpha)‖ * ‖alpha‖ ^ n :=
    mul_pos (mul_pos zero_lt_two norm_c2_mul_psi_sub_alpha_pos) (pow_pos norm_alpha_pos n)
  exact ⟨fun h ↦ neg_of_mul_neg_right h hpos.le, fun h ↦ mul_neg_of_pos_of_neg hpos h⟩

/-- The normalized phase angle $v(n) := (\gamma + n \zeta) \bmod 2\pi \in [0, 2\pi)$
(`trib2.tex:230`). -/
noncomputable def phaseAngle (n : ℕ) : ℝ :=
  2 * Real.pi * Int.fract ((gammaAngle + (n : ℝ) * zetaAngle) / (2 * Real.pi))

theorem phaseAngle_def (n : ℕ) :
    phaseAngle n =
      2 * Real.pi * Int.fract ((gammaAngle + (n : ℝ) * zetaAngle) / (2 * Real.pi)) := by
  rfl

/-- For every $n \in \mathbb{N}$, $v(n) \in [0, 2\pi)$. -/
theorem phaseAngle_mem_Ico (n : ℕ) : phaseAngle n ∈ Set.Ico 0 (2 * Real.pi) := by
  rw [phaseAngle_def]
  have h2pi : 0 < 2 * Real.pi := by positivity
  refine ⟨mul_nonneg h2pi.le (Int.fract_nonneg _), ?_⟩
  calc
    2 * Real.pi * Int.fract ((gammaAngle + (n : ℝ) * zetaAngle) / (2 * Real.pi)) <
        2 * Real.pi * 1 := mul_lt_mul_of_pos_left (Int.fract_lt_one _) h2pi
    _ = 2 * Real.pi := mul_one _

private lemma c2_mul_psi_sub_alpha_mul_alpha_pow_polar (n : ℕ) :
    c2 * ((psi : ℂ) - alpha) * alpha ^ n =
      ((‖c2 * ((psi : ℂ) - alpha)‖ * ‖alpha‖ ^ n : ℝ) : ℂ) *
        Complex.exp (((gammaAngle + (n : ℝ) * zetaAngle : ℝ) : ℂ) * Complex.I) := by
  rw [gammaAngle_def, zetaAngle_def]
  let w : ℂ := c2 * ((psi : ℂ) - alpha)
  have hw := (Complex.norm_mul_exp_arg_mul_I w).symm
  have ha := (Complex.norm_mul_exp_arg_mul_I alpha).symm
  calc
    w * alpha ^ n =
        ((‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I)) *
          ((‖alpha‖ : ℂ) * Complex.exp ((Complex.arg alpha : ℂ) * Complex.I)) ^ n := by
      rw [← hw, ← ha]
    _ = ((‖w‖ : ℂ) * (‖alpha‖ : ℂ) ^ n) *
          (Complex.exp ((Complex.arg w : ℂ) * Complex.I) *
            Complex.exp ((n : ℂ) * ((Complex.arg alpha : ℂ) * Complex.I))) := by
      rw [mul_pow, ← Complex.exp_nat_mul]
      ring
    _ = ((‖w‖ * ‖alpha‖ ^ n : ℝ) : ℂ) *
          Complex.exp (((Complex.arg w + (n : ℝ) * Complex.arg alpha : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      push_cast
      ring_nf

/-- For every $n \in \mathbb{N}$, $v(n) \ne 0$ (Formalization Note: `trib2.tex:231–232` omits the
boundary value $v(n) = 0$; it never occurs because $v(n) = 0$ would make
$c_2(\psi - \alpha)\alpha^n$ positive real, forcing $(\alpha / |\alpha|)^{4(n+1)} = 1$). -/
theorem phaseAngle_ne_zero (n : ℕ) : phaseAngle n ≠ 0 := by
  intro h0
  rw [phaseAngle_def, mul_eq_zero] at h0
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hfract : Int.fract ((gammaAngle + (n : ℝ) * zetaAngle) / (2 * Real.pi)) = 0 :=
    h0.resolve_left h2pi
  rw [Int.fract_eq_iff] at hfract
  obtain ⟨_, _, k, hk⟩ := hfract
  have hangle : gammaAngle + (n : ℝ) * zetaAngle = (k : ℝ) * (2 * Real.pi) := by
    rw [← div_eq_iff h2pi]
    linarith
  have hangle_c :
      ((gammaAngle + (n : ℝ) * zetaAngle : ℝ) : ℂ) * Complex.I =
        (k : ℂ) * (2 * Real.pi * Complex.I) := by
    have h1 : ((gammaAngle + (n : ℝ) * zetaAngle : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi) := by
      exact_mod_cast hangle
    linear_combination Complex.I * h1
  have hexp :
      Complex.exp (((gammaAngle + (n : ℝ) * zetaAngle : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [hangle_c, Complex.exp_int_mul_two_pi_mul_I]
  let r : ℝ := ‖c2 * ((psi : ℂ) - alpha)‖ * ‖alpha‖ ^ n
  have hprod : c2 * ((psi : ℂ) - alpha) * alpha ^ n = (r : ℂ) := by
    rw [c2_mul_psi_sub_alpha_mul_alpha_pow_polar, hexp, mul_one]
  have hab_ne : alpha - beta ≠ 0 := sub_ne_zero.mpr alpha_ne_beta
  have hpow_eq : -(alpha ^ (n + 1)) = (r : ℂ) * (alpha - beta) := by
    calc
      -(alpha ^ (n + 1)) = (-alpha / (alpha - beta)) * alpha ^ n * (alpha - beta) := by
        field_simp
        ring
      _ = c2 * ((psi : ℂ) - alpha) * alpha ^ n * (alpha - beta) := by
        rw [c2_mul_psi_sub_alpha]
      _ = (r : ℂ) * (alpha - beta) := by
        rw [hprod]
  have hre : (alpha ^ (n + 1)).re = 0 := by
    have h1 := congrArg Complex.re hpow_eq
    rw [Complex.neg_re, alpha_sub_beta] at h1
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul,
      sub_self] at h1
    linarith
  have hsum_zero : alpha ^ (n + 1) + beta ^ (n + 1) = 0 := by
    have hconj : beta ^ (n + 1) = starRingEnd ℂ (alpha ^ (n + 1)) := by
      rw [← conj_alpha, map_pow]
    rw [hconj]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.conj_re, Complex.zero_re, hre, add_zero]
    · simp only [Complex.add_im, Complex.conj_im, Complex.zero_im, add_neg_cancel]
  have hab_pow : alpha ^ (n + 1) = -(beta ^ (n + 1)) := eq_neg_of_add_eq_zero_left hsum_zero
  have hbn : beta ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) beta_ne_zero
  have hsq_pow : (alphaUnit ^ 2) ^ (n + 1) = -1 := by
    rw [alphaUnit_sq, div_pow, hab_pow, neg_div, div_self hbn]
  have hpow_one : alphaUnit ^ (4 * (n + 1)) = 1 := by
    have h4 : 4 * (n + 1) = 2 * (n + 1) * 2 := by ring
    rw [h4, pow_mul, pow_mul, hsq_pow]
    norm_num
  exact alphaUnit_pow_ne_one (by omega) hpow_one

private lemma cos_phaseAngle (n : ℕ) :
    Real.cos (phaseAngle n) = Real.cos (gammaAngle + (n : ℝ) * zetaAngle) := by
  rw [phaseAngle_def]
  let x : ℝ := (gammaAngle + (n : ℝ) * zetaAngle) / (2 * Real.pi)
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hsplit :
      2 * Real.pi * Int.fract x =
        (gammaAngle + (n : ℝ) * zetaAngle) + ((-⌊x⌋ : ℤ) : ℝ) * (2 * Real.pi) := by
    have hx : gammaAngle + (n : ℝ) * zetaAngle = 2 * Real.pi * x := by
      dsimp [x]
      field_simp
    rw [hx]
    unfold Int.fract
    push_cast
    ring
  rw [hsplit, Real.cos_add_int_mul_two_pi]

/-- For every $n \in \mathbb{N}$, $v(n) \ne \pi / 2$ (Formalization Note: `trib2.tex:231–232` omits
the boundary value $v(n) = \pi / 2$; it never occurs because $\psi T_n - T_{n+1} \ne 0$). -/
theorem phaseAngle_ne_pi_div_two (n : ℕ) : phaseAngle n ≠ Real.pi / 2 := by
  intro h
  have hcos : Real.cos (gammaAngle + (n : ℝ) * zetaAngle) = 0 := by
    rw [← cos_phaseAngle, h, Real.cos_pi_div_two]
  have hres : tribResidual n = 0 := by
    rw [tribResidual_eq_cos, hcos, mul_zero]
  exact tribResidual_ne_zero_all n hres

/-- For every $n \in \mathbb{N}$, $v(n) \ne 3\pi / 2$ (Formalization Note: `trib2.tex:231–232` omits
the boundary value $v(n) = 3\pi / 2$; it never occurs because $\psi T_n - T_{n+1} \ne 0$). -/
theorem phaseAngle_ne_three_pi_div_two (n : ℕ) : phaseAngle n ≠ 3 * Real.pi / 2 := by
  intro h
  have hcos : Real.cos (gammaAngle + (n : ℝ) * zetaAngle) = 0 := by
    rw [← cos_phaseAngle, h]
    have h3 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [h3, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have hres : tribResidual n = 0 := by
    rw [tribResidual_eq_cos, hcos, mul_zero]
  exact tribResidual_ne_zero_all n hres

private lemma cos_pos_of_phaseAngle_mem {n : ℕ}
    (h : (0 < phaseAngle n ∧ phaseAngle n < Real.pi / 2) ∨ 3 * Real.pi / 2 < phaseAngle n) :
    0 < Real.cos (phaseAngle n) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases h with ⟨h0, hhalf⟩ | h3half
  · exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hhalf⟩
  · have hlt : phaseAngle n < 2 * Real.pi := (phaseAngle_mem_Ico n).2
    rw [← Real.cos_sub_two_pi]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

private lemma cos_neg_of_phaseAngle_mem {n : ℕ}
    (h : Real.pi / 2 < phaseAngle n ∧ phaseAngle n < 3 * Real.pi / 2) :
    Real.cos (phaseAngle n) < 0 := by
  have hcos : Real.cos (phaseAngle n) = -Real.cos (phaseAngle n - Real.pi) := by
    rw [Real.cos_sub_pi, neg_neg]
  rw [hcos, neg_lt_zero]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma phaseAngle_cases (n : ℕ) :
    ((0 < phaseAngle n ∧ phaseAngle n < Real.pi / 2) ∨ 3 * Real.pi / 2 < phaseAngle n) ∨
      (Real.pi / 2 < phaseAngle n ∧ phaseAngle n < 3 * Real.pi / 2) := by
  have h0 : 0 < phaseAngle n :=
    lt_of_le_of_ne (phaseAngle_mem_Ico n).1 (phaseAngle_ne_zero n).symm
  rcases lt_or_gt_of_ne (phaseAngle_ne_pi_div_two n) with hlt1 | hgt1
  · exact Or.inl (Or.inl ⟨h0, hlt1⟩)
  · rcases lt_or_gt_of_ne (phaseAngle_ne_three_pi_div_two n) with hlt2 | hgt2
    · exact Or.inr ⟨hgt1, hlt2⟩
    · exact Or.inl (Or.inr hgt2)

/-- Exact phase criterion for $c(T_n) = 1$ when $n \ge 5$ (`trib2.tex:231–232`):
$c(T_n) = 1 \iff 0 < v(n) < \pi / 2 \;\vee\; 3\pi / 2 < v(n)$. -/
theorem cSeq_tribonacci_eq_one_iff_phaseAngle {n : ℕ} (hn : 5 ≤ n) :
    cSeq (tribonacci n) = 1 ↔
      (0 < phaseAngle n ∧ phaseAngle n < Real.pi / 2) ∨ 3 * Real.pi / 2 < phaseAngle n := by
  rw [cSeq_tribonacci_eq_one_iff_cos_pos hn, ← cos_phaseAngle]
  refine ⟨fun hcos ↦ ?_, cos_pos_of_phaseAngle_mem⟩
  rcases phaseAngle_cases n with h1 | h2
  · exact h1
  · exfalso
    linarith [cos_neg_of_phaseAngle_mem h2]

/-- Exact phase criterion for $c(T_n) = 2$ when $n \ge 5$ (`trib2.tex:231–232`):
$c(T_n) = 2 \iff \pi / 2 < v(n) < 3\pi / 2$. -/
theorem cSeq_tribonacci_eq_two_iff_phaseAngle {n : ℕ} (hn : 5 ≤ n) :
    cSeq (tribonacci n) = 2 ↔
      Real.pi / 2 < phaseAngle n ∧ phaseAngle n < 3 * Real.pi / 2 := by
  rw [cSeq_tribonacci_eq_two_iff_cos_lt_zero hn, ← cos_phaseAngle]
  refine ⟨fun hcos ↦ ?_, cos_neg_of_phaseAngle_mem⟩
  rcases phaseAngle_cases n with h1 | h2
  · exfalso
    linarith [cos_pos_of_phaseAngle_mem h1]
  · exact h2

private lemma cos_gammaAngle_add_eq_cos_fract (m : ℕ) :
    Real.cos (gammaAngle + (m : ℝ) * zetaAngle) =
      Real.cos (2 * Real.pi *
        Int.fract (gammaAngle / (2 * Real.pi) + (m : ℝ) * (zetaAngle / (2 * Real.pi)))) := by
  let x : ℝ := gammaAngle / (2 * Real.pi) + (m : ℝ) * (zetaAngle / (2 * Real.pi))
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hsplit :
      gammaAngle + (m : ℝ) * zetaAngle =
        2 * Real.pi * Int.fract x + (⌊x⌋ : ℝ) * (2 * Real.pi) := by
    have hx : gammaAngle + (m : ℝ) * zetaAngle = 2 * Real.pi * x := by
      dsimp [x]
      field_simp
    rw [hx]
    unfold Int.fract
    ring
  rw [hsplit, Real.cos_add_int_mul_two_pi]

private lemma cSeq_tribonacci_eq_one_of_fract_mem_Ioo {m : ℕ} (hm : 5 ≤ m)
    (h : Int.fract (gammaAngle / (2 * Real.pi) + (m : ℝ) * (zetaAngle / (2 * Real.pi))) ∈
      Set.Ioo (0 : ℝ) (1 / 4)) :
    cSeq (tribonacci m) = 1 := by
  rw [cSeq_tribonacci_eq_one_iff_cos_pos hm, cos_gammaAngle_add_eq_cos_fract]
  apply Real.cos_pos_of_mem_Ioo
  have hpi : 0 < Real.pi := Real.pi_pos
  exact ⟨by nlinarith [h.1], by nlinarith [h.2]⟩

private lemma cSeq_tribonacci_eq_one_of_fract_mem_Ioo_top {m : ℕ} (hm : 5 ≤ m)
    (h : Int.fract (gammaAngle / (2 * Real.pi) + (m : ℝ) * (zetaAngle / (2 * Real.pi))) ∈
      Set.Ioo (3 / 4 : ℝ) 1) :
    cSeq (tribonacci m) = 1 := by
  rw [cSeq_tribonacci_eq_one_iff_cos_pos hm, cos_gammaAngle_add_eq_cos_fract]
  let u : ℝ := Int.fract (gammaAngle / (2 * Real.pi) + (m : ℝ) * (zetaAngle / (2 * Real.pi)))
  have hcos : Real.cos (2 * Real.pi * u) = Real.cos (2 * Real.pi * u - 2 * Real.pi) :=
    (Real.cos_sub_two_pi (2 * Real.pi * u)).symm
  rw [hcos]
  apply Real.cos_pos_of_mem_Ioo
  have hpi : 0 < Real.pi := Real.pi_pos
  exact ⟨by nlinarith [h.1], by nlinarith [h.2]⟩

private lemma cSeq_tribonacci_eq_two_of_fract_mem_Ioo {m : ℕ} (hm : 5 ≤ m)
    (h : Int.fract (gammaAngle / (2 * Real.pi) + (m : ℝ) * (zetaAngle / (2 * Real.pi))) ∈
      Set.Ioo (1 / 4 : ℝ) (3 / 4)) :
    cSeq (tribonacci m) = 2 := by
  rw [cSeq_tribonacci_eq_two_iff_cos_lt_zero hm, cos_gammaAngle_add_eq_cos_fract]
  let u : ℝ := Int.fract (gammaAngle / (2 * Real.pi) + (m : ℝ) * (zetaAngle / (2 * Real.pi)))
  have hcos : Real.cos (2 * Real.pi * u) = -Real.cos (2 * Real.pi * u - Real.pi) := by
    rw [Real.cos_sub_pi, neg_neg]
  rw [hcos, neg_lt_zero]
  apply Real.cos_pos_of_mem_Ioo
  have hpi : 0 < Real.pi := Real.pi_pos
  exact ⟨by nlinarith [h.1], by nlinarith [h.2]⟩

/-- **Case 1 of Theorem 1** (sharp repair of `trib2.tex:243–248`):
If $0 < \{\zeta d / (2\pi)\} < 1 / 2$ (i.e., $0 < \zeta d \bmod 2\pi < \pi$), then for every
$N \in \mathbb{N}$ there exists $m \ge N$ (with $m \ge 5$) such that
$c(T_m) = 1$ and $c(T_{m+d}) = 2$. -/
theorem exists_cSeq_tribonacci_one_two_of_case1 {d : ℕ}
    (hd0 : 0 < Int.fract ((d : ℝ) * (zetaAngle / (2 * Real.pi))))
    (hd1 : Int.fract ((d : ℝ) * (zetaAngle / (2 * Real.pi))) < 1 / 2)
    (N : ℕ) :
    ∃ m ≥ N, 5 ≤ m ∧ cSeq (tribonacci m) = 1 ∧ cSeq (tribonacci (m + d)) = 2 := by
  let θ : ℝ := zetaAngle / (2 * Real.pi)
  let γ₀ : ℝ := gammaAngle / (2 * Real.pi)
  let δ : ℝ := Int.fract ((d : ℝ) * θ)
  let a : ℝ := max 0 (1 / 4 - δ)
  let b : ℝ := 1 / 4
  have ha : 0 ≤ a := le_max_left 0 (1 / 4 - δ)
  have hab : a < b := max_lt (by norm_num) (by dsimp [b, δ, θ] at hd0 ⊢; linarith)
  have hb : b ≤ 1 := by norm_num
  obtain ⟨m, hm_ge, hm_mem⟩ :=
    kronecker_fract_mem_Ioo irrational_zetaAngle_div_two_pi γ₀ ha hab hb (max N 5)
  have hmN : N ≤ m := le_trans (le_max_left N 5) hm_ge
  have hm5 : 5 ≤ m := le_trans (le_max_right N 5) hm_ge
  refine ⟨m, hmN, hm5, ?_, ?_⟩
  · apply cSeq_tribonacci_eq_one_of_fract_mem_Ioo hm5
    exact ⟨lt_of_le_of_lt ha hm_mem.1, hm_mem.2⟩
  · apply cSeq_tribonacci_eq_two_of_fract_mem_Ioo (by omega)
    let u : ℝ := Int.fract (γ₀ + (m : ℝ) * θ)
    have hu_gt : 1 / 4 - δ < u := lt_of_le_of_lt (le_max_right 0 (1 / 4 - δ)) hm_mem.1
    have hu_lt : u < 1 / 4 := hm_mem.2
    have hadd_fract :
        Int.fract (γ₀ + ((m + d : ℕ) : ℝ) * θ) = u + δ := by
      have hint :
          γ₀ + ((m + d : ℕ) : ℝ) * θ =
            (u + δ) + ((⌊γ₀ + (m : ℝ) * θ⌋ + ⌊(d : ℝ) * θ⌋ : ℤ) : ℝ) := by
        change γ₀ + ((m + d : ℕ) : ℝ) * θ =
          (Int.fract (γ₀ + (m : ℝ) * θ) + Int.fract ((d : ℝ) * θ)) +
            ((⌊γ₀ + (m : ℝ) * θ⌋ + ⌊(d : ℝ) * θ⌋ : ℤ) : ℝ)
        unfold Int.fract
        rw [Nat.cast_add, Int.cast_add]
        ring
      rw [hint, Int.fract_add_intCast, Int.fract_eq_iff]
      dsimp [δ, θ] at hd1 ⊢
      exact ⟨by linarith, by linarith, ⟨0, by simp⟩⟩
    rw [hadd_fract]
    dsimp [δ, θ] at hd1 ⊢
    exact ⟨by linarith, by linarith⟩

/-- **Case 2 of Theorem 1** (sharp repair of `trib2.tex:252–256`):
If $1 / 2 < \{\zeta d / (2\pi)\}$ (i.e., $\pi < \zeta d \bmod 2\pi < 2\pi$), then for every
$N \in \mathbb{N}$ there exists $m \ge N$ (with $m \ge 5$) such that
$c(T_m) = 2$ and $c(T_{m+d}) = 1$. -/
theorem exists_cSeq_tribonacci_two_one_of_case2 {d : ℕ}
    (hd : 1 / 2 < Int.fract ((d : ℝ) * (zetaAngle / (2 * Real.pi))))
    (N : ℕ) :
    ∃ m ≥ N, 5 ≤ m ∧ cSeq (tribonacci m) = 2 ∧ cSeq (tribonacci (m + d)) = 1 := by
  let θ : ℝ := zetaAngle / (2 * Real.pi)
  let γ₀ : ℝ := gammaAngle / (2 * Real.pi)
  let δ : ℝ := Int.fract ((d : ℝ) * θ)
  have hδ_lt : δ < 1 := Int.fract_lt_one _
  let η : ℝ := 1 - δ
  have hη_pos : 0 < η := by dsimp [η, δ, θ] at hδ_lt ⊢; linarith
  have hη_lt : η < 1 / 2 := by dsimp [η, δ, θ] at hd ⊢; linarith
  let a : ℝ := max (1 / 4) η
  let b : ℝ := η + 1 / 4
  have ha : 0 ≤ a := le_trans (by norm_num) (le_max_left (1 / 4) η)
  have hab : a < b := max_lt (by dsimp [b]; linarith) (by dsimp [b]; linarith)
  have hb : b ≤ 1 := by dsimp [b]; linarith
  obtain ⟨m, hm_ge, hm_mem⟩ :=
    kronecker_fract_mem_Ioo irrational_zetaAngle_div_two_pi γ₀ ha hab hb (max N 5)
  have hmN : N ≤ m := le_trans (le_max_left N 5) hm_ge
  have hm5 : 5 ≤ m := le_trans (le_max_right N 5) hm_ge
  refine ⟨m, hmN, hm5, ?_, ?_⟩
  · apply cSeq_tribonacci_eq_two_of_fract_mem_Ioo hm5
    have hlt_b : Int.fract (γ₀ + (m : ℝ) * θ) < η + 1 / 4 := hm_mem.2
    exact ⟨lt_of_le_of_lt (le_max_left (1 / 4) η) hm_mem.1, by linarith⟩
  · apply cSeq_tribonacci_eq_one_of_fract_mem_Ioo (by omega)
    let u : ℝ := Int.fract (γ₀ + (m : ℝ) * θ)
    have hu_gt : η < u := lt_of_le_of_lt (le_max_right (1 / 4) η) hm_mem.1
    have hu_lt : u < η + 1 / 4 := hm_mem.2
    have hadd_fract :
        Int.fract (γ₀ + ((m + d : ℕ) : ℝ) * θ) = u - η := by
      have hint :
          γ₀ + ((m + d : ℕ) : ℝ) * θ =
            (u - η) + ((⌊γ₀ + (m : ℝ) * θ⌋ + ⌊(d : ℝ) * θ⌋ + 1 : ℤ) : ℝ) := by
        change γ₀ + ((m + d : ℕ) : ℝ) * θ =
          (Int.fract (γ₀ + (m : ℝ) * θ) - (1 - Int.fract ((d : ℝ) * θ))) +
            ((⌊γ₀ + (m : ℝ) * θ⌋ + ⌊(d : ℝ) * θ⌋ + 1 : ℤ) : ℝ)
        unfold Int.fract
        rw [Nat.cast_add, Int.cast_add, Int.cast_add, Int.cast_one]
        ring
      rw [hint, Int.fract_add_intCast, Int.fract_eq_iff]
      exact ⟨by linarith, by linarith, ⟨0, by simp⟩⟩
    rw [hadd_fract]
    exact ⟨by linarith, by linarith⟩

/-- For every step $d \ge 1$ and threshold $N \in \mathbb{N}$, there exists $m \ge N$ (with
$m \ge 5$) such that $c(T_m) \ne c(T_{m+d})$. -/
theorem exists_cSeq_tribonacci_ne_add {d : ℕ} (hd : 1 ≤ d) (N : ℕ) :
    ∃ m ≥ N, 5 ≤ m ∧ cSeq (tribonacci m) ≠ cSeq (tribonacci (m + d)) := by
  let θ : ℝ := zetaAngle / (2 * Real.pi)
  let δ : ℝ := Int.fract ((d : ℝ) * θ)
  have hd_real : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hδ_ne_zero : δ ≠ 0 := by
    intro h0
    rw [Int.fract_eq_iff] at h0
    obtain ⟨z, hz⟩ := h0.2.2
    have hrat : θ = (((z : ℤ) / (d : ℚ) : ℚ) : ℝ) := by
      push_cast
      rw [eq_div_iff hd_real]
      linear_combination hz
    exact irrational_zetaAngle_div_two_pi.ne_rat _ hrat
  have hδ_pos : 0 < δ := lt_of_le_of_ne (Int.fract_nonneg _) hδ_ne_zero.symm
  have hδ_ne_half : δ ≠ 1 / 2 := by
    intro hhalf
    have hfl : (d : ℝ) * θ = (⌊(d : ℝ) * θ⌋ : ℝ) + 1 / 2 := by
      change Int.fract ((d : ℝ) * θ) = 1 / 2 at hhalf
      unfold Int.fract at hhalf
      linarith
    have hrat : θ = (((2 * ⌊(d : ℝ) * θ⌋ + 1 : ℤ) / (2 * (d : ℚ)) : ℚ) : ℝ) := by
      rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast,
        Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one,
        eq_div_iff (mul_ne_zero two_ne_zero hd_real)]
      linear_combination 2 * hfl
    exact irrational_zetaAngle_div_two_pi.ne_rat _ hrat
  rcases lt_or_gt_of_ne hδ_ne_half with hcase1 | hcase2
  · obtain ⟨m, hmN, hm5, h1, h2⟩ :=
      exists_cSeq_tribonacci_one_two_of_case1 hδ_pos hcase1 N
    exact ⟨m, hmN, hm5, by omega⟩
  · obtain ⟨m, hmN, hm5, h1, h2⟩ :=
      exists_cSeq_tribonacci_two_one_of_case2 hcase2 N
    exact ⟨m, hmN, hm5, by omega⟩

/-- For every $d \ge 1$, the set $\{m \in \mathbb{N} \mid c(T_m) \ne c(T_{m+d})\}$ is infinite
(line 238 of `trib2.tex`). -/
theorem infinite_cSeq_tribonacci_ne_add {d : ℕ} (hd : 1 ≤ d) :
    {m : ℕ | cSeq (tribonacci m) ≠ cSeq (tribonacci (m + d))}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro n
  obtain ⟨m, hm, _, hne⟩ := exists_cSeq_tribonacci_ne_add hd (n + 1)
  exact ⟨m, hne, by omega⟩

/-- **Myhill-Nerode distinguishability of Tribonacci inputs for $c(n)$** (lines 200–201 and
260–263 of `trib2.tex`):
For all $i < j$, there exists $k \in \mathbb{N}$ such that $c(T_{i+k}) \ne c(T_{j+k})$. -/
theorem exists_cSeq_tribonacci_ne {i j : ℕ} (hij : i < j) :
    ∃ k : ℕ, cSeq (tribonacci (i + k)) ≠ cSeq (tribonacci (j + k)) := by
  have hd : 1 ≤ j - i := by omega
  obtain ⟨m, hm_ge, _, hne⟩ := exists_cSeq_tribonacci_ne_add hd (i + 6)
  refine ⟨m - i, ?_⟩
  have hik : i + (m - i) = m := by omega
  have hjk : j + (m - i) = m + (j - i) := by omega
  rwa [hik, hjk]

/-- Natural-number form of Myhill-Nerode distinguishability for `cNatSeq`. -/
theorem exists_cNatSeq_tribonacci_ne {i j : ℕ} (hij : i < j) :
    ∃ k : ℕ, cNatSeq (tribonacci (i + k)) ≠ cNatSeq (tribonacci (j + k)) := by
  obtain ⟨k, hk⟩ := exists_cSeq_tribonacci_ne hij
  refine ⟨k, fun h ↦ hk ?_⟩
  rw [← natCast_cNatSeq (tribonacci (i + k)), ← natCast_cNatSeq (tribonacci (j + k)), h]

/-! ### 4. Source Erratum 2 Counterexamples (`trib2.tex:243–256`) -/

private lemma zetaAngle_mem_Ioo : zetaAngle ∈ Set.Ioo (-Real.pi) (-Real.pi / 2) := by
  rw [zetaAngle_def]
  have him : alpha.im < 0 := by rw [alpha_im]; linarith [tribDiscSqrt_pos]
  have hre : alpha.re < 0 := by rw [alpha_re]; linarith [one_lt_psi]
  have hsin : Real.sin alpha.arg < 0 := by
    rw [Complex.sin_arg]
    exact div_neg_of_neg_of_pos him norm_alpha_pos
  have hlt0 : alpha.arg < 0 := by
    by_contra hge
    push Not at hge
    have hnn := Real.sin_nonneg_of_nonneg_of_le_pi hge (Complex.arg_le_pi alpha)
    linarith
  have hgtpi : -Real.pi < alpha.arg := Complex.neg_pi_lt_arg alpha
  have hcos : Real.cos alpha.arg < 0 := by
    rw [Complex.cos_arg alpha_ne_zero]
    exact div_neg_of_neg_of_pos hre norm_alpha_pos
  have hlt_half : alpha.arg < -Real.pi / 2 := by
    by_contra hge
    push Not at hge
    have hnn :=
      Real.cos_nonneg_of_mem_Icc (x := alpha.arg) ⟨by linarith, by linarith [Real.pi_pos]⟩
    linarith
  exact ⟨hgtpi, hlt_half⟩

private lemma gammaAngle_mem_Ioo : gammaAngle ∈ Set.Ioo (Real.pi / 2) Real.pi := by
  rw [gammaAngle_def]
  let w : ℂ := c2 * ((psi : ℂ) - alpha)
  have hw_eq : w = ⟨alpha.im / tribDiscSqrt, -alpha.re / tribDiscSqrt⟩ := by
    change c2 * ((psi : ℂ) - alpha) = _
    rw [c2_mul_psi_sub_alpha, alpha_sub_beta]
    have hd : tribDiscSqrt ≠ 0 := tribDiscSqrt_pos.ne'
    have hden : (⟨0, -tribDiscSqrt⟩ : ℂ) ≠ 0 := by
      intro h; exact hd (by simpa using congrArg Complex.im h)
    rw [div_eq_iff hden]
    apply Complex.ext
    · simp only [Complex.neg_re, Complex.mul_re, mul_zero, zero_sub]
      field_simp
    · simp only [Complex.neg_im, Complex.mul_im, mul_zero, add_zero]
      field_simp
  have hw_re : w.re < 0 := by
    rw [hw_eq]; exact div_neg_of_neg_of_pos (by rw [alpha_im]; linarith [tribDiscSqrt_pos])
      tribDiscSqrt_pos
  have hw_im : 0 < w.im := by
    rw [hw_eq]; exact div_pos (by rw [alpha_re]; linarith [one_lt_psi]) tribDiscSqrt_pos
  have hw_ne : w ≠ 0 := by intro h; rw [h] at hw_re; simp at hw_re
  have hsin : 0 < Real.sin w.arg := by
    rw [Complex.sin_arg]
    exact div_pos hw_im norm_c2_mul_psi_sub_alpha_pos
  have hpos : 0 < w.arg := by
    by_contra hle
    push Not at hle
    have hnp : Real.sin w.arg ≤ 0 := by
      have h1 := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hle)
        (by linarith [Complex.neg_pi_lt_arg w])
      rw [Real.sin_neg] at h1
      linarith
    linarith
  have hlt_pi : w.arg < Real.pi := by
    refine lt_of_le_of_ne (Complex.arg_le_pi w) fun hpi ↦ ?_
    rw [hpi, Real.sin_pi] at hsin
    linarith
  have hcos : Real.cos w.arg < 0 := by
    rw [Complex.cos_arg hw_ne]
    exact div_neg_of_neg_of_pos hw_re norm_c2_mul_psi_sub_alpha_pos
  have hgt_half : Real.pi / 2 < w.arg := by
    by_contra hle
    push Not at hle
    have hnn := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩
    linarith
  exact ⟨hgt_half, hlt_pi⟩

/-- **Source Erratum 2a (`trib2.tex:252–256`, Case 2 with $\gamma$ restored)**:
For $d = 1$, $\delta = \zeta \bmod 2\pi \in (\pi, 3\pi/2)$ lies in Case 2, with
$\tau = 2\pi - \delta \in (\pi/2, \pi)$. Even when $v(m) = (\gamma + m\zeta) \bmod 2\pi$ is used
instead of $m\zeta \bmod 2\pi$, the printed interval $v(m) \in (3\pi/2 - \tau, 3\pi/2)$ fails to
imply $c(T_{m+1}) = 1$: for every $N$ there exists $m \ge N$ ($m \ge 5$) with
$v(m) \in (3\pi/2 - \tau, 3\pi/2)$ yet $c(T_{m+1}) = 2 \ne 1$. -/
theorem erratum_case2_gamma_interval_false (N : ℕ) :
    let θ := zetaAngle / (2 * Real.pi)
    let γ₀ := gammaAngle / (2 * Real.pi)
    let δ := 2 * Real.pi * Int.fract ((1 : ℕ) * θ)
    let τ := 2 * Real.pi - δ
    (Real.pi < δ ∧ δ < 2 * Real.pi) ∧
      ∃ m ≥ N, 5 ≤ m ∧
        2 * Real.pi * Int.fract (γ₀ + (m : ℝ) * θ) ∈ Set.Ioo (3 * Real.pi / 2 - τ) (3 * Real.pi / 2)
          ∧ cSeq (tribonacci (m + 1)) = 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hz := zetaAngle_mem_Ioo
  have hz_div_gt : -(1 : ℝ) / 2 < zetaAngle / (2 * Real.pi) := by
    rw [div_lt_div_iff₀ (by norm_num) h2pi]; linarith [hz.1]
  have hz_div_lt : zetaAngle / (2 * Real.pi) < 0 :=
    div_neg_of_neg_of_pos (by linarith [hz.2]) h2pi
  have hfr1 : Int.fract (zetaAngle / (2 * Real.pi)) = zetaAngle / (2 * Real.pi) + 1 :=
    Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨-1, by push_cast; ring⟩⟩
  have hδ_eq : 2 * Real.pi * Int.fract (((1 : ℕ) : ℝ) * (zetaAngle / (2 * Real.pi))) =
      zetaAngle + 2 * Real.pi := by
    rw [Nat.cast_one, one_mul, hfr1]; field_simp
  have hτ_eq : 2 * Real.pi - 2 * Real.pi * Int.fract (((1 : ℕ) : ℝ) * (zetaAngle / (2 * Real.pi))) =
      -zetaAngle := by linarith
  refine ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, ?_⟩
  let η : ℝ := -zetaAngle / (2 * Real.pi)
  have hη_gt : 1 / 4 < η := by
    dsimp [η]; rw [div_lt_div_iff₀ (by norm_num) h2pi]; linarith [hz.2]
  have hη_lt : η < 1 / 2 := by
    dsimp [η]; rw [div_lt_div_iff₀ h2pi (by norm_num)]; linarith [hz.1]
  obtain ⟨m, hm_ge, hm_mem⟩ :=
    kronecker_fract_mem_Ioo irrational_zetaAngle_div_two_pi (gammaAngle / (2 * Real.pi))
      (show 0 ≤ η + 1 / 4 by linarith) (show η + 1 / 4 < 3 / 4 by linarith)
      (by norm_num) (max N 5)
  have hmN : N ≤ m := le_trans (le_max_left N 5) hm_ge
  have hm5 : 5 ≤ m := le_trans (le_max_right N 5) hm_ge
  refine ⟨m, hmN, hm5, ?_, ?_⟩
  · rw [hτ_eq]
    have hη_mul : 2 * Real.pi * η = -zetaAngle := by dsimp [η]; field_simp
    exact ⟨by nlinarith [hm_mem.1, hη_gt, hη_mul], by nlinarith [hm_mem.2]⟩
  · apply cSeq_tribonacci_eq_two_of_fract_mem_Ioo (by omega)
    let u := Int.fract (gammaAngle / (2 * Real.pi) + (m : ℝ) * (zetaAngle / (2 * Real.pi)))
    have hfr_succ :
        Int.fract (gammaAngle / (2 * Real.pi) + ((m + 1 : ℕ) : ℝ) * (zetaAngle / (2 * Real.pi))) =
          u - η := by
      have hint :
          gammaAngle / (2 * Real.pi) + ((m + 1 : ℕ) : ℝ) * (zetaAngle / (2 * Real.pi)) =
            (u - η) + ((⌊gammaAngle / (2 * Real.pi) + (m : ℝ) * (zetaAngle / (2 * Real.pi))⌋ : ℤ) :
              ℝ) := by
        dsimp [u, η]; unfold Int.fract; push_cast; ring
      rw [hint, Int.fract_add_intCast, Int.fract_eq_iff]
      exact ⟨by linarith [hm_mem.1, hη_gt], by linarith [hm_mem.2, hη_gt], ⟨0, by simp⟩⟩
    rw [hfr_succ]
    exact ⟨by linarith [hm_mem.1], by linarith [hm_mem.2, hη_gt]⟩

/-- **Source Erratum 2b (`trib2.tex:252–256`, Case 2 literal $m\zeta \bmod 2\pi$ omitting
$\gamma$)**: for $d = 1$ (Case 2), omitting $\gamma$ in `trib2.tex:255` produces infinitely many
$m \ge 5$ with $m\zeta \bmod 2\pi \in (3\pi/2 - \tau, 3\pi/2)$ yet $c(T_m) = 1 \ne 2$. -/
theorem erratum_case2_literal_false (N : ℕ) :
    let θ := zetaAngle / (2 * Real.pi)
    let δ := 2 * Real.pi * Int.fract ((1 : ℕ) * θ)
    let τ := 2 * Real.pi - δ
    ∃ m ≥ N, 5 ≤ m ∧
      2 * Real.pi * Int.fract ((m : ℝ) * θ) ∈ Set.Ioo (3 * Real.pi / 2 - τ) (3 * Real.pi / 2) ∧
        cSeq (tribonacci m) = 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hz := zetaAngle_mem_Ioo
  have hg := gammaAngle_mem_Ioo
  let γ₀ := gammaAngle / (2 * Real.pi)
  have hγ_gt : 1 / 4 < γ₀ := by
    dsimp [γ₀]; rw [div_lt_div_iff₀ (by norm_num) h2pi]; linarith [hg.1]
  have hγ_lt : γ₀ < 1 / 2 := by
    dsimp [γ₀]; rw [div_lt_div_iff₀ h2pi (by norm_num)]; linarith [hg.2]
  let a : ℝ := 3 / 4 - γ₀
  let b : ℝ := 1 - γ₀
  have hz_div_gt : -(1 : ℝ) / 2 < zetaAngle / (2 * Real.pi) := by
    rw [div_lt_div_iff₀ (by norm_num) h2pi]; linarith [hz.1]
  have hz_div_lt : zetaAngle / (2 * Real.pi) < 0 :=
    div_neg_of_neg_of_pos (by linarith [hz.2]) h2pi
  have hfr1 : Int.fract (zetaAngle / (2 * Real.pi)) = zetaAngle / (2 * Real.pi) + 1 :=
    Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨-1, by push_cast; ring⟩⟩
  have hτ_eq :
      2 * Real.pi - 2 * Real.pi * Int.fract (((1 : ℕ) : ℝ) * (zetaAngle / (2 * Real.pi))) =
        -zetaAngle := by
    rw [Nat.cast_one, one_mul, hfr1]; field_simp; ring
  let lo : ℝ := max (3 / 4 - (-zetaAngle / (2 * Real.pi))) a
  let hi : ℝ := min (3 / 4) b
  have hlo_lt_hi : lo < hi := by
    have h1 : 3 / 4 - (-zetaAngle / (2 * Real.pi)) < 1 / 2 := by
      have : 1 / 4 < -zetaAngle / (2 * Real.pi) := by
        rw [div_lt_div_iff₀ (by norm_num) h2pi]; linarith [hz.2]
      linarith
    have h2 : a < 1 / 2 := by dsimp [a]; linarith
    have h3 : 1 / 2 < b := by dsimp [b]; linarith
    exact lt_min (max_lt (by linarith) (by linarith)) (max_lt (by linarith) (by linarith))
  have hlo_nn : 0 ≤ lo := le_trans (by dsimp [a]; linarith) (le_max_right _ _)
  have hhi_le : hi ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  obtain ⟨m, hm_ge, hm_mem⟩ :=
    kronecker_fract_mem_Ioo irrational_zetaAngle_div_two_pi 0 hlo_nn hlo_lt_hi hhi_le (max N 5)
  have hmN : N ≤ m := le_trans (le_max_left N 5) hm_ge
  have hm5 : 5 ≤ m := le_trans (le_max_right N 5) hm_ge
  simp only [zero_add] at hm_mem
  refine ⟨m, hmN, hm5, ?_, ?_⟩
  · rw [hτ_eq]
    have hleft : 3 / 4 - (-zetaAngle / (2 * Real.pi)) <
        Int.fract ((m : ℝ) * (zetaAngle / (2 * Real.pi))) :=
      lt_of_le_of_lt (le_max_left _ _) hm_mem.1
    have hright : Int.fract ((m : ℝ) * (zetaAngle / (2 * Real.pi))) < 3 / 4 :=
      lt_of_lt_of_le hm_mem.2 (min_le_left _ _)
    have hmul : 2 * Real.pi * (-zetaAngle / (2 * Real.pi)) = -zetaAngle := by field_simp
    exact ⟨by nlinarith, by nlinarith⟩
  · apply cSeq_tribonacci_eq_one_of_fract_mem_Ioo_top hm5
    let u := Int.fract ((m : ℝ) * (zetaAngle / (2 * Real.pi)))
    have hu_gt : 3 / 4 - γ₀ < u := lt_of_le_of_lt (le_max_right _ _) hm_mem.1
    have hu_lt : u < 1 - γ₀ := lt_of_lt_of_le hm_mem.2 (min_le_right _ _)
    have hfr_add : Int.fract (γ₀ + (m : ℝ) * (zetaAngle / (2 * Real.pi))) = γ₀ + u := by
      have hint :
          γ₀ + (m : ℝ) * (zetaAngle / (2 * Real.pi)) =
            (γ₀ + u) + ((⌊(m : ℝ) * (zetaAngle / (2 * Real.pi))⌋ : ℤ) : ℝ) := by
        dsimp [u]; unfold Int.fract; ring
      rw [hint, Int.fract_add_intCast, Int.fract_eq_iff]
      exact ⟨by linarith, by linarith, ⟨0, by simp⟩⟩
    rw [hfr_add]
    exact ⟨by linarith, by linarith⟩

/-- **Source Erratum 2c (`trib2.tex:243–248`, Case 1 with $\gamma$ restored)**:
There exists $d \ge 1$ in Case 1 ($0 < \delta < \pi/2$, so $\tau = \pi - \delta > \pi/2$) such that
even with $\gamma$ restored, for every $N$ there exists $m \ge N$ ($m \ge 5$) with
$v(m) \in (\pi/2 - \tau, \pi/2)$ yet $c(T_{m+d}) = 1 \ne 2$. -/
theorem erratum_case1_gamma_interval_false :
    let θ := zetaAngle / (2 * Real.pi)
    let γ₀ := gammaAngle / (2 * Real.pi)
    ∃ d : ℕ, 1 ≤ d ∧
      let δ := 2 * Real.pi * Int.fract ((d : ℝ) * θ)
      let τ := Real.pi - δ
      (0 < δ ∧ δ < Real.pi) ∧
        ∀ N : ℕ, ∃ m ≥ N, 5 ≤ m ∧
          2 * Real.pi * Int.fract (γ₀ + (m : ℝ) * θ) ∈ Set.Ioo (Real.pi / 2 - τ) (Real.pi / 2) ∧
            cSeq (tribonacci (m + d)) = 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  obtain ⟨d, hd1, hd_mem⟩ :=
    kronecker_fract_mem_Ioo irrational_zetaAngle_div_two_pi 0 (by norm_num : (0 : ℝ) ≤ 0)
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1) 1
  simp only [zero_add] at hd_mem
  refine ⟨d, hd1, ⟨by nlinarith [hd_mem.1], by nlinarith [hd_mem.2]⟩, fun N ↦ ?_⟩
  let θ := zetaAngle / (2 * Real.pi)
  let γ₀ := gammaAngle / (2 * Real.pi)
  let δ₀ := Int.fract ((d : ℝ) * θ)
  obtain ⟨m, hm_ge, hm_mem⟩ :=
    kronecker_fract_mem_Ioo irrational_zetaAngle_div_two_pi γ₀ (by norm_num : (0 : ℝ) ≤ 0)
      (show (0 : ℝ) < 1 / 4 - δ₀ by dsimp [δ₀, θ]; linarith [hd_mem.2])
      (show 1 / 4 - δ₀ ≤ 1 by dsimp [δ₀, θ]; linarith [hd_mem.1]) (max N 5)
  have hmN : N ≤ m := le_trans (le_max_left N 5) hm_ge
  have hm5 : 5 ≤ m := le_trans (le_max_right N 5) hm_ge
  refine ⟨m, hmN, hm5, ?_, ?_⟩
  · constructor
    · have : Real.pi / 2 - (Real.pi - 2 * Real.pi * δ₀) < 0 := by
        dsimp [δ₀, θ]; nlinarith [hd_mem.2]
      have hpos : 0 < 2 * Real.pi * Int.fract (γ₀ + (m : ℝ) * θ) :=
        mul_pos (by positivity) hm_mem.1
      linarith
    · dsimp [δ₀, θ] at hm_mem ⊢
      nlinarith [hm_mem.2, hd_mem.1]
  · apply cSeq_tribonacci_eq_one_of_fract_mem_Ioo (by omega)
    let u := Int.fract (γ₀ + (m : ℝ) * θ)
    have hfr_add : Int.fract (γ₀ + ((m + d : ℕ) : ℝ) * θ) = u + δ₀ := by
      have hint :
          γ₀ + ((m + d : ℕ) : ℝ) * θ =
            (u + δ₀) + ((⌊γ₀ + (m : ℝ) * θ⌋ + ⌊(d : ℝ) * θ⌋ : ℤ) : ℝ) := by
        dsimp [u, δ₀]; unfold Int.fract; rw [Nat.cast_add, Int.cast_add]; ring
      rw [hint, Int.fract_add_intCast, Int.fract_eq_iff]
      dsimp [u, δ₀, θ] at hm_mem hd_mem ⊢
      exact ⟨by linarith [hm_mem.1, hd_mem.1], by linarith [hm_mem.2], ⟨0, by simp⟩⟩
    rw [hfr_add]
    dsimp [u, δ₀, θ] at hm_mem hd_mem ⊢
    exact ⟨by linarith [hm_mem.1, hd_mem.1], by linarith [hm_mem.2]⟩

/-- **Source Erratum 2d (`trib2.tex:243–248`, Case 1 literal $m\zeta \bmod 2\pi$ omitting
$\gamma$)**: there exists $d \ge 1$ in Case 1 ($0 < \delta < \pi/2$, so
$\tau = \pi - \delta > \pi/2$) such that omitting $\gamma$ in `trib2.tex:247` produces
infinitely many $m \ge 5$ with $m\zeta \bmod 2\pi \in (\pi/2 - \tau, \pi/2)$ yet
$c(T_m) = 2 \ne 1$. -/
theorem erratum_case1_literal_false :
    let θ := zetaAngle / (2 * Real.pi)
    ∃ d : ℕ, 1 ≤ d ∧
      let δ := 2 * Real.pi * Int.fract ((d : ℝ) * θ)
      let τ := Real.pi - δ
      (0 < δ ∧ δ < Real.pi) ∧
        ∀ N : ℕ, ∃ m ≥ N, 5 ≤ m ∧
          2 * Real.pi * Int.fract ((m : ℝ) * θ) ∈ Set.Ioo (Real.pi / 2 - τ) (Real.pi / 2) ∧
            cSeq (tribonacci m) = 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hg := gammaAngle_mem_Ioo
  let θ : ℝ := zetaAngle / (2 * Real.pi)
  let γ₀ : ℝ := gammaAngle / (2 * Real.pi)
  have hγ_gt : 1 / 4 < γ₀ := by
    dsimp [γ₀]; rw [div_lt_div_iff₀ (by norm_num) h2pi]; linarith [hg.1]
  have hγ_lt : γ₀ < 1 / 2 := by
    dsimp [γ₀]; rw [div_lt_div_iff₀ h2pi (by norm_num)]; linarith [hg.2]
  obtain ⟨d, hd1, hd_mem⟩ :=
    kronecker_fract_mem_Ioo irrational_zetaAngle_div_two_pi 0 (by norm_num : (0 : ℝ) ≤ 0)
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1) 1
  simp only [zero_add] at hd_mem
  refine ⟨d, hd1, ⟨by nlinarith [hd_mem.1], by nlinarith [hd_mem.2]⟩, fun N ↦ ?_⟩
  obtain ⟨m, hm_ge, hm_mem⟩ :=
    kronecker_fract_mem_Ioo irrational_zetaAngle_div_two_pi 0 (by norm_num : (0 : ℝ) ≤ 0)
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1) (max N 5)
  have hmN : N ≤ m := le_trans (le_max_left N 5) hm_ge
  have hm5 : 5 ≤ m := le_trans (le_max_right N 5) hm_ge
  simp only [zero_add] at hm_mem
  refine ⟨m, hmN, hm5, ?_, ?_⟩
  · constructor
    · have : Real.pi / 2 - (Real.pi - 2 * Real.pi * Int.fract ((d : ℝ) * θ)) < 0 := by
        dsimp [θ]; nlinarith [hd_mem.2]
      have hpos : 0 < 2 * Real.pi * Int.fract ((m : ℝ) * θ) :=
        mul_pos h2pi hm_mem.1
      linarith
    · nlinarith [hm_mem.2]
  · apply cSeq_tribonacci_eq_two_of_fract_mem_Ioo hm5
    let u := Int.fract ((m : ℝ) * θ)
    have hfr_add : Int.fract (γ₀ + (m : ℝ) * θ) = γ₀ + u := by
      have hint : γ₀ + (m : ℝ) * θ = (γ₀ + u) + ((⌊(m : ℝ) * θ⌋ : ℤ) : ℝ) := by
        dsimp [u]; unfold Int.fract; ring
      rw [hint, Int.fract_add_intCast, Int.fract_eq_iff]
      dsimp [u, θ]
      exact ⟨by linarith [hm_mem.1], by linarith [hm_mem.2], ⟨0, by simp⟩⟩
    rw [hfr_add]
    dsimp [u, θ]
    exact ⟨by linarith [hm_mem.1], by linarith [hm_mem.2]⟩

end Papers.arxiv_2510_10834
