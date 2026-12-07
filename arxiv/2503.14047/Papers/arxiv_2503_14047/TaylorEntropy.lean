module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basheer Joudeh, Boris Škorić, "Numerical
   evaluation of Gaussian mixture entropy", arXiv:2503.14047 (v2),
   https://arxiv.org/abs/2503.14047. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2503_14047.GaussianProduct

/-!
# Taylor Series Approximation of Gaussian Mixture Entropy (Section 2.2 & Appendix C)

This module formalizes Section 2.2 (Theorem 1, Eq. (10)–(14)) and Appendix C (Eq. (34)–(44)) of
Basheer Joudeh and Boris Škorić, *"Numerical evaluation of Gaussian mixture entropy"*
(`arXiv:2503.14047v2`).

We define the shifted Taylor variable $Z = 1 - m^{-1} f_{\mathbf{X}}(\mathbf{x})$ (`taylorShift`),
prove the logarithm Taylor expansion (Eq. (10)) and its partial-sum lower bound on $0 \le y \le m$,
establish the binomial identities of Appendix C (Eq. (40)–(42)) and the coefficient expansion
$\tilde{c}_{k, a} \mapsto c_a^{\mathrm{Taylor}}$ (Eq. (34)–(39)), prove Theorem 1 (Eq. (11)–(13)),
monotonicity and the analytic lower bound $\bar{h}_{C, m}^{\mathrm{Taylor}}(\mathbf{X}) \le
h(\mathbf{X})$ for $f_{\mathbf{X}} \le m$, and derive convergence and the infinite series
representation of $h(\mathbf{X})$ (Eq. (14)) on the full strict radius of convergence
$f_{\mathbf{X}} \le M < 2 m$.
-/

@[expose] public section

namespace Papers.arxiv_2503_14047

open Convexity Filter MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal NNReal Matrix Topology

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

/-! ### Section 2.2, Eq. (10): Shifted Variable $Z = 1 - y / m$ and Logarithm Taylor Series -/

/-- Shifted Taylor expansion variable $Z \equiv 1 - m^{-1} y$ (Section 2.2, Eq. (10)). -/
noncomputable def taylorShift (m y : ℝ) : ℝ :=
  1 - y / m

/-- Definitional unfolding of `taylorShift`. -/
theorem taylorShift_def (m y : ℝ) : taylorShift m y = 1 - y / m := rfl

/-- Complementary identity $1 - Z = y / m$ for `taylorShift`. -/
@[simp, grind =]
theorem one_sub_taylorShift (m y : ℝ) : 1 - taylorShift m y = y / m := by
  rw [taylorShift_def]; ring

/-- At $y = 0$, `taylorShift m 0 = 1`. -/
@[simp, grind =]
theorem taylorShift_zero (m : ℝ) : taylorShift m 0 = 1 := by
  simp [taylorShift_def]

/-- At $y = m \ne 0$, `taylorShift m m = 0`. -/
@[simp, grind =]
theorem taylorShift_self {m : ℝ} (hm : m ≠ 0) : taylorShift m m = 0 := by
  rw [taylorShift_def, div_self hm, sub_self]

/-- Nonnegativity $0 \le Z$ whenever $0 < m$ and $y \le m$. -/
theorem taylorShift_nonneg {m y : ℝ} (hm : 0 < m) (hy : y ≤ m) : 0 ≤ taylorShift m y := by
  rw [taylorShift_def, sub_nonneg, div_le_one hm]
  exact hy

/-- Upper bound $Z \le 1$ whenever $0 < m$ and $0 \le y$. -/
theorem taylorShift_le_one {m y : ℝ} (hm : 0 < m) (hy : 0 ≤ y) : taylorShift m y ≤ 1 := by
  rw [taylorShift_def, sub_le_self_iff]
  exact div_nonneg hy hm.le

/-- Strict upper bound $Z < 1$ whenever $0 < m$ and $0 < y$. -/
theorem taylorShift_lt_one {m y : ℝ} (hm : 0 < m) (hy : 0 < y) : taylorShift m y < 1 := by
  rw [taylorShift_def, sub_lt_self_iff]
  exact div_pos hy hm

/-- Range inclusion $Z \in [0, 1]$ whenever $0 < m$ and $0 \le y \le m$ (Section 2.2, line 287). -/
theorem taylorShift_mem_Icc_zero_one {m y : ℝ} (hm : 0 < m) (hy₀ : 0 ≤ y) (hym : y ≤ m) :
    taylorShift m y ∈ Set.Icc 0 1 :=
  ⟨taylorShift_nonneg hm hym, taylorShift_le_one hm hy₀⟩

/-- Characterization of the Taylor convergence condition $|Z| < 1$ for $m > 0$:
$|1 - y / m| < 1 \iff 0 < y \wedge y < 2 m$ (Section 2.2, line 287). -/
theorem abs_taylorShift_lt_one_iff {m y : ℝ} (hm : 0 < m) :
    |taylorShift m y| < 1 ↔ 0 < y ∧ y < 2 * m := by
  rw [taylorShift_def, abs_lt]
  constructor
  · rintro ⟨h1, h2⟩
    have hy_div_pos : 0 < y / m := by linarith
    have hy_div_lt : y / m < 2 := by linarith
    exact ⟨(div_pos_iff_of_pos_right hm).mp hy_div_pos, (div_lt_iff₀ hm).mp hy_div_lt⟩
  · rintro ⟨hy₀, hy2⟩
    have hy_div_pos : 0 < y / m := div_pos hy₀ hm
    have hy_div_lt : y / m < 2 := (div_lt_iff₀ hm).mpr hy2
    constructor <;> linarith

/-- Strict radius-of-convergence bound $|Z| < 1$ whenever $0 < m$ and $0 < y < 2 m$. -/
theorem abs_taylorShift_lt_one {m y : ℝ} (hm : 0 < m) (hy₀ : 0 < y) (hy2 : y < 2 * m) :
    |taylorShift m y| < 1 :=
  (abs_taylorShift_lt_one_iff hm).mpr ⟨hy₀, hy2⟩

/-- For $m = f_{\max} / 2$ with $f_{\max} > 0$ and $0 \le y \le f_{\max}$, $Z \in [-1, 1]$
(Section 2.2, line 287). -/
theorem taylorShift_half_mem_Icc {f_max y : ℝ} (hf : 0 < f_max) (hy₀ : 0 ≤ y) (hyf : y ≤ f_max) :
    taylorShift (f_max / 2) y ∈ Set.Icc (-1) 1 := by
  have hm : 0 < f_max / 2 := half_pos hf
  refine ⟨?_, taylorShift_le_one hm hy₀⟩
  rw [taylorShift_def]
  have hdiv : y / (f_max / 2) ≤ 2 := by
    rw [div_le_iff₀ hm]; linarith
  linarith

/-- For $m = f_{\max} / 2$ with $f_{\max} > 0$ and $0 < y < f_{\max}$, $|Z| < 1$
(Section 2.2, line 287). -/
theorem abs_taylorShift_half_lt_one {f_max y : ℝ} (hf : 0 < f_max) (hy₀ : 0 < y)
    (hyf : y < f_max) : |taylorShift (f_max / 2) y| < 1 :=
  abs_taylorShift_lt_one (half_pos hf) hy₀ (by linarith)

/-- Nonnegativity of the $k$-th Taylor term $y Z^k / k$ when $0 < m$ and $0 \le y \le m$
(Section 1.3, line 213). -/
theorem mul_taylorShift_pow_div_nonneg {m y : ℝ} (hm : 0 < m) (hy₀ : 0 ≤ y) (hym : y ≤ m)
    (k : ℕ) : 0 ≤ y * (taylorShift m y) ^ k / (k : ℝ) := by
  have hZ : 0 ≤ taylorShift m y := taylorShift_nonneg hm hym
  positivity

/-- **Section 2.2, Eq. (10)** (`\label{flnftaylor}`): exact Taylor series expansion
$-y \ln(y / m) = \sum_{k=0}^{\infty} y Z^{k+1} / (k + 1)$ for $0 < m$ and $0 < y < 2 m$. -/
theorem hasSum_taylorShift_pow_div {m y : ℝ} (hm : 0 < m) (hy₀ : 0 < y) (hy2 : y < 2 * m) :
    HasSum (fun k : ℕ ↦ y * (taylorShift m y) ^ (k + 1) / ((k : ℝ) + 1))
      (-y * Real.log (y / m)) := by
  have hZ : |taylorShift m y| < 1 := abs_taylorShift_lt_one hm hy₀ hy2
  have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one hZ).mul_left y
  rw [one_sub_taylorShift, mul_neg, ← neg_mul] at hlog
  exact hlog.congr_fun fun k ↦ (mul_div_assoc' y _ _).symm

/-- **Section 2.2, Eq. (10)** (`\label{flnftaylor}`) in `tsum` form for $0 < m$ and
$0 \le y < 2 m$ (including $y = 0$). -/
theorem tsum_taylorShift_pow_div {m y : ℝ} (hm : 0 < m) (hy₀ : 0 ≤ y) (hy2 : y < 2 * m) :
    -y * Real.log (y / m) = ∑' k : ℕ, y * (taylorShift m y) ^ (k + 1) / ((k : ℝ) + 1) := by
  rcases hy₀.eq_or_lt with rfl | hy_pos
  · simp
  · exact (hasSum_taylorShift_pow_div hm hy_pos hy2).tsum_eq.symm

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, f k = ∑ k ∈ Finset.range N, f (k + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp [add_comm]

/-- Pointwise convergence of the truncated logarithm Taylor series
$\sum_{k=1}^{C-1} y Z^k / k \to -y \ln(y / m)$ as $C \to \infty$ for $0 < m$ and
$0 \le y < 2 m$. -/
theorem tendsto_sum_taylorShift_pow_div {m y : ℝ} (hm : 0 < m) (hy₀ : 0 ≤ y) (hy2 : y < 2 * m) :
    Tendsto (fun C : ℕ ↦ ∑ k ∈ Finset.Icc 1 (C - 1), y * (taylorShift m y) ^ k / (k : ℝ))
      atTop (𝓝 (-y * Real.log (y / m))) := by
  have hshift :
      (fun C : ℕ ↦ ∑ k ∈ Finset.Icc 1 (C - 1), y * (taylorShift m y) ^ k / (k : ℝ)) =
        fun C : ℕ ↦ ∑ k ∈ Finset.range (C - 1),
          y * (taylorShift m y) ^ (k + 1) / ((k : ℝ) + 1) := by
    ext C
    rw [sum_Icc_one_eq_sum_range]
    push_cast
    rfl
  rw [hshift]
  rcases hy₀.eq_or_lt with rfl | hy_pos
  · simp
  · exact (hasSum_taylorShift_pow_div hm hy_pos hy2).tendsto_sum_nat.comp
      (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.sub_le_sub_right h 1)
        fun n ↦ ⟨n + 1, le_rfl⟩)

/-- Pointwise partial-sum lower bound $\sum_{k=1}^{C-1} y Z^k / k \le -y \ln(y / m)$ on
$0 \le y \le m$ for $m > 0$. -/
theorem sum_taylorShift_pow_div_le_neg_mul_log {m y : ℝ} (hm : 0 < m) (hy₀ : 0 ≤ y) (hym : y ≤ m)
    (C : ℕ) :
    ∑ k ∈ Finset.Icc 1 (C - 1), y * (taylorShift m y) ^ k / (k : ℝ) ≤
      -y * Real.log (y / m) := by
  rw [sum_Icc_one_eq_sum_range]
  rcases hy₀.eq_or_lt with rfl | hy_pos
  · simp
  · have hy2 : y < 2 * m := by linarith
    have hsum := hasSum_taylorShift_pow_div hm hy_pos hy2
    have hle := hsum.summable.sum_le_tsum (Finset.range (C - 1)) fun k _ ↦ by
      simpa [Nat.cast_add, Nat.cast_one] using mul_taylorShift_pow_div_nonneg hm hy₀ hym (k + 1)
    simpa [Nat.cast_add, Nat.cast_one, hsum.tsum_eq] using hle

/-! ### Appendix C, Eq. (40)–(42): Binomial Identities -/

/-- **Appendix C, Eq. (41)**: $\frac{1}{a} \binom{a}{b} = \frac{1}{b} \binom{a - 1}{b - 1}$ for
$a, b \ne 0$. -/
theorem div_mul_choose_eq_div_mul_choose {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (1 / (a : ℝ)) * (Nat.choose a b : ℝ) =
      (1 / (b : ℝ)) * (Nat.choose (a - 1) (b - 1) : ℝ) := by
  have hnat : a * Nat.choose (a - 1) (b - 1) = Nat.choose a b * b := by
    simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero ha),
      Nat.sub_add_cancel (Nat.pos_of_ne_zero hb)] using
      Nat.add_one_mul_choose_eq (a - 1) (b - 1)
  have hreal : (a : ℝ) * (Nat.choose (a - 1) (b - 1) : ℝ) = (Nat.choose a b : ℝ) * (b : ℝ) := by
    exact_mod_cast hnat
  have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  rw [one_div_mul_eq_div, one_div_mul_eq_div, div_eq_div_iff ha' hb']
  linarith

/-- **Appendix C, Eq. (42) (hockey-stick identity)**:
$\sum_{j=0}^{m} \binom{n + j}{n} = \binom{n + m + 1}{n + 1}$ and
$\binom{n + m + 1}{n + 1} = \binom{n + m + 1}{m}$. -/
theorem sum_range_add_choose_eq (n m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), Nat.choose (n + j) n = Nat.choose (n + m + 1) (n + 1) ∧
      Nat.choose (n + m + 1) (n + 1) = Nat.choose (n + m + 1) m := by
  refine ⟨?_, ?_⟩
  · simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using Nat.sum_range_add_choose m n
  · exact Nat.choose_symm_of_eq_add (by omega)

/-- **Appendix C, Eq. (40)**:
$\sum_{k=a}^{N} \frac{1}{k} \binom{k}{a} = \frac{1}{a} \binom{N}{a}$ for $a \ge 1$. -/
theorem sum_Icc_inv_mul_choose {a N : ℕ} (ha : 1 ≤ a) :
    ∑ k ∈ Finset.Icc a N, (1 / (k : ℝ)) * (Nat.choose k a : ℝ) =
      (1 / (a : ℝ)) * (Nat.choose N a : ℝ) := by
  rcases lt_or_ge N a with hlt | hle
  · rw [Finset.Icc_eq_empty_of_lt hlt, Finset.sum_empty, Nat.choose_eq_zero_of_lt hlt,
      Nat.cast_zero, mul_zero]
  · have hcongr :
        ∑ k ∈ Finset.Icc a N, (1 / (k : ℝ)) * (Nat.choose k a : ℝ) =
          (1 / (a : ℝ)) * ∑ k ∈ Finset.Icc a N, (Nat.choose (k - 1) (a - 1) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hka : a ≤ k := (Finset.mem_Icc.mp hk).1
      exact div_mul_choose_eq_div_mul_choose (by omega) (by omega)
    rw [hcongr]
    congr 1
    obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha
    have hN : 1 ≤ N := le_trans ha hle
    obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_le' hN
    have hreindex :
        ∑ k ∈ Finset.Icc (a' + 1) (N' + 1), (Nat.choose (k - 1) a' : ℝ) =
          ∑ m ∈ Finset.Icc a' N', (Nat.choose m a' : ℝ) := by
      rw [← Finset.Ico_add_one_right_eq_Icc (a' + 1) (N' + 1),
        ← Finset.Ico_add_one_right_eq_Icc a' N']
      simpa using
        (Finset.sum_Ico_add' (fun m : ℕ ↦ (Nat.choose (m - 1) a' : ℝ)) a' (N' + 1) 1).symm
    simp only [Nat.add_sub_cancel] at hreindex ⊢
    rw [hreindex, ← Nat.cast_sum, Nat.sum_Icc_choose]

/-- **Appendix C, Eq. (39)–(40)** starting at $k = 1$:
$\sum_{k=1}^{N} \frac{1}{k} \binom{k}{a} = \frac{1}{a} \binom{N}{a}$ for $a \ge 1$. -/
theorem sum_Icc_one_inv_mul_choose {a N : ℕ} (ha : 1 ≤ a) :
    ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) * (Nat.choose k a : ℝ) =
      (1 / (a : ℝ)) * (Nat.choose N a : ℝ) := by
  rw [← sum_Icc_inv_mul_choose ha]
  refine (Finset.sum_subset (Finset.Icc_subset_Icc ha le_rfl) fun k hk hnot ↦ ?_).symm
  rw [Finset.mem_Icc] at hk hnot
  have hlt : k < a := by omega
  simp [Nat.choose_eq_zero_of_lt hlt]

/-! ### Appendix C, Eq. (34)–(39) & Theorem 1 Polynomial Coefficients (Eq. (11)) -/

/-- Two-index Taylor term coefficient
$\tilde{c}_{k, a} = \binom{k}{a - 1} \frac{(-1)^{a + 1}}{k \, m^{a - 1}}$ (Appendix C, Eq. (36)). -/
noncomputable def taylorTermCoeff (m : ℝ) (k a : ℕ) : ℝ :=
  (Nat.choose k (a - 1) : ℝ) * (-1 : ℝ) ^ (a + 1) / ((k : ℝ) * m ^ (a - 1))

/-- Definitional unfolding of `taylorTermCoeff`. -/
theorem taylorTermCoeff_def (m : ℝ) (k a : ℕ) :
    taylorTermCoeff m k a =
      (Nat.choose k (a - 1) : ℝ) * (-1 : ℝ) ^ (a + 1) / ((k : ℝ) * m ^ (a - 1)) := rfl

/-- For $a > k + 1$, `taylorTermCoeff m k a = 0`. -/
theorem taylorTermCoeff_eq_zero_of_gt (m : ℝ) {k a : ℕ} (ha : k + 1 < a) :
    taylorTermCoeff m k a = 0 := by
  rw [taylorTermCoeff_def, Nat.choose_eq_zero_of_lt (by omega)]
  simp

/-- **Appendix C, Eq. (34)**: binomial expansion of $y Z^k$:
$y (1 - y / m)^k = -m \sum_{a=1}^{k+1} \binom{k}{a - 1} (-1)^a \frac{y^a}{m^a}$ for $m \ne 0$. -/
theorem mul_taylorShift_pow_eq_sum {m : ℝ} (hm : m ≠ 0) (y : ℝ) (k : ℕ) :
    y * (taylorShift m y) ^ k =
      -m * ∑ a ∈ Finset.Icc 1 (k + 1),
        (Nat.choose k (a - 1) : ℝ) * (-1 : ℝ) ^ a * (y ^ a / m ^ a) := by
  rw [sum_Icc_one_eq_sum_range, Finset.mul_sum, taylorShift_def,
    show 1 - y / m = -(y / m) + 1 by ring, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [Nat.add_sub_cancel, one_pow, mul_one]
  have hneg : -(y / m) = (-1 : ℝ) * (y / m) := by ring
  rw [hneg, mul_pow, div_pow, pow_succ, pow_succ y, pow_succ m]
  field_simp [hm]

/-- **Appendix C, Eq. (35)**: expansion of the $k$-th Taylor term
$y Z^k / k = \sum_{a=1}^{k+1} \tilde{c}_{k, a} y^a$ for $m \ne 0$. -/
theorem div_mul_taylorShift_pow_eq_sum_taylorTermCoeff {m : ℝ} (hm : m ≠ 0) (y : ℝ) (k : ℕ) :
    y * (taylorShift m y) ^ k / (k : ℝ) =
      ∑ a ∈ Finset.Icc 1 (k + 1), taylorTermCoeff m k a * y ^ a := by
  rw [mul_taylorShift_pow_eq_sum hm y k, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  have hm_pow : m ^ a = m ^ (a - 1) * m := by
    rw [← pow_succ, Nat.sub_add_cancel ha1]
  rw [taylorTermCoeff_def, hm_pow, pow_succ (-1 : ℝ)]
  field_simp [hm]

/-- Extending the inner sum of $\tilde{c}_{k, a} y^a$ from $a \in [1, k + 1]$ to $a \in [1, C]$
whenever $k + 1 \le C$ (Appendix C, Eq. (37)). -/
theorem sum_Icc_taylorTermCoeff_eq_of_le (m y : ℝ) {k C : ℕ} (hkC : k + 1 ≤ C) :
    ∑ a ∈ Finset.Icc 1 (k + 1), taylorTermCoeff m k a * y ^ a =
      ∑ a ∈ Finset.Icc 1 C, taylorTermCoeff m k a * y ^ a := by
  refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hkC) fun a ha hnot ↦ ?_
  rw [Finset.mem_Icc] at ha hnot
  rw [taylorTermCoeff_eq_zero_of_gt m (by omega), zero_mul]

/-- Taylor polynomial coefficients $c_a^{\mathrm{Taylor}}$ of Theorem 1, Eq. (11). -/
noncomputable def taylorPolyCoeff (C : ℕ) (m : ℝ) (a : ℕ) : ℝ :=
  if a = 1 then (harmonic (C - 1) : ℝ)
  else ((-1 : ℝ) ^ (a + 1) / m ^ (a - 1)) * (1 / ((a : ℝ) - 1)) *
    (Nat.choose (C - 1) (a - 1) : ℝ)

/-- Definitional unfolding of `taylorPolyCoeff`. -/
theorem taylorPolyCoeff_def (C : ℕ) (m : ℝ) (a : ℕ) :
    taylorPolyCoeff C m a =
      if a = 1 then (harmonic (C - 1) : ℝ)
      else ((-1 : ℝ) ^ (a + 1) / m ^ (a - 1)) * (1 / ((a : ℝ) - 1)) *
        (Nat.choose (C - 1) (a - 1) : ℝ) := rfl

/-- At $a = 1$, $c_1^{\mathrm{Taylor}} = H_{C - 1}$ (Theorem 1, Eq. (11)). -/
@[simp, grind =]
theorem taylorPolyCoeff_one (C : ℕ) (m : ℝ) :
    taylorPolyCoeff C m 1 = (harmonic (C - 1) : ℝ) := by
  simp [taylorPolyCoeff_def]

/-- For $a \ne 1$, $c_a^{\mathrm{Taylor}} = \frac{(-1)^{a+1}}{m^{a-1}} \frac{1}{a-1}
\binom{C-1}{a-1}$ (Theorem 1, Eq. (11)). -/
theorem taylorPolyCoeff_of_ne_one (C : ℕ) (m : ℝ) {a : ℕ} (ha : a ≠ 1) :
    taylorPolyCoeff C m a =
      ((-1 : ℝ) ^ (a + 1) / m ^ (a - 1)) * (1 / ((a : ℝ) - 1)) *
        (Nat.choose (C - 1) (a - 1) : ℝ) := by
  simp [taylorPolyCoeff_def, ha]

/-- **Appendix C, Eq. (38)**: $\sum_{k=1}^{C-1} \tilde{c}_{k, 1} = H_{C-1} =
c_1^{\mathrm{Taylor}}$. -/
theorem sum_taylorTermCoeff_one (C : ℕ) (m : ℝ) :
    ∑ k ∈ Finset.Icc 1 (C - 1), taylorTermCoeff m k 1 = (harmonic (C - 1) : ℝ) := by
  rw [sum_Icc_one_eq_sum_range, harmonic, Rat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [taylorTermCoeff_def, one_div]

/-- **Appendix C, Eq. (39)**: for $a \ge 2$,
$\sum_{k=1}^{C-1} \tilde{c}_{k, a} = c_a^{\mathrm{Taylor}}$. -/
theorem sum_taylorTermCoeff_of_two_le (C : ℕ) (m : ℝ) {a : ℕ} (ha : 2 ≤ a) :
    ∑ k ∈ Finset.Icc 1 (C - 1), taylorTermCoeff m k a = taylorPolyCoeff C m a := by
  have hfactor :
      ∑ k ∈ Finset.Icc 1 (C - 1), taylorTermCoeff m k a =
        ((-1 : ℝ) ^ (a + 1) / m ^ (a - 1)) *
          ∑ k ∈ Finset.Icc 1 (C - 1), (1 / (k : ℝ)) * (Nat.choose k (a - 1) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [taylorTermCoeff_def]
    ring
  have ha1 : 1 ≤ a - 1 := by omega
  have ha_ne : a ≠ 1 := by omega
  have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hfactor, sum_Icc_one_inv_mul_choose ha1, hcast, taylorPolyCoeff_of_ne_one C m ha_ne,
    mul_assoc]

/-- **Appendix C, Eq. (38)–(39) combined**: for all $a \ge 1$,
$\sum_{k=1}^{C-1} \tilde{c}_{k, a} = c_a^{\mathrm{Taylor}}$. -/
theorem sum_taylorTermCoeff_eq_taylorPolyCoeff (C : ℕ) (m : ℝ) {a : ℕ} (ha : 1 ≤ a) :
    ∑ k ∈ Finset.Icc 1 (C - 1), taylorTermCoeff m k a = taylorPolyCoeff C m a := by
  rcases eq_or_lt_of_le ha with rfl | hlt
  · rw [sum_taylorTermCoeff_one, taylorPolyCoeff_one]
  · exact sum_taylorTermCoeff_of_two_le C m hlt

/-- **Appendix C, Eq. (37) / Theorem 1 polynomial identity**: truncating the logarithm Taylor
series after $C - 1$ terms yields the degree-$C$ polynomial in $y$ with coefficients
`taylorPolyCoeff C m a`:
$\sum_{k=1}^{C-1} \frac{y Z^k}{k} = \sum_{a=1}^{C} c_a^{\mathrm{Taylor}} y^a$. -/
theorem sum_taylorShift_pow_div_eq_sum_taylorPolyCoeff {m : ℝ} (hm : m ≠ 0) (y : ℝ) (C : ℕ) :
    ∑ k ∈ Finset.Icc 1 (C - 1), y * (taylorShift m y) ^ k / (k : ℝ) =
      ∑ a ∈ Finset.Icc 1 C, taylorPolyCoeff C m a * y ^ a := by
  have hinner :
      ∑ k ∈ Finset.Icc 1 (C - 1), y * (taylorShift m y) ^ k / (k : ℝ) =
        ∑ k ∈ Finset.Icc 1 (C - 1), ∑ a ∈ Finset.Icc 1 C, taylorTermCoeff m k a * y ^ a := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hkC : k + 1 ≤ C := by omega
    rw [div_mul_taylorShift_pow_eq_sum_taylorTermCoeff hm y k,
      sum_Icc_taylorTermCoeff_eq_of_le m y hkC]
  rw [hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [← Finset.sum_mul, sum_taylorTermCoeff_eq_taylorPolyCoeff C m (Finset.mem_Icc.mp ha).1]

/-! ### Section 2.2, Theorem 1 (Eq. (11)–(13)): Taylor Entropy Approximation & Lower Bound -/

/-- Scaled mixture moment term $B_a = \frac{(-1)^a}{m^a} \int f_{\mathbf{X}}^a$
(Theorem 1, Eq. (13)). -/
noncomputable def taylorMomentTerm (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) (K : κ → Matrix ι ι ℝ) (m : ℝ) (a : ℕ) : ℝ :=
  ((-1 : ℝ) ^ a / m ^ a) * mixturePowerIntegralSum p w K a

/-- Definitional unfolding of `taylorMomentTerm`. -/
theorem taylorMomentTerm_def (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) (K : κ → Matrix ι ι ℝ) (m : ℝ) (a : ℕ) :
    taylorMomentTerm p w K m a =
      ((-1 : ℝ) ^ a / m ^ a) * mixturePowerIntegralSum p w K a := rfl

/-- At $a = 1$, $B_1 = -1 / m$ whenever $\forall j, K_j \succ 0$. -/
@[simp, grind =]
theorem taylorMomentTerm_one (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef) (m : ℝ) :
    taylorMomentTerm p w K m 1 = -1 / m := by
  simp [taylorMomentTerm_def, mixturePowerIntegralSum_one p w hK]

/-- Closed-form Taylor differential entropy approximation
$\bar{h}_{C, m}^{\mathrm{Taylor}}(\mathbf{X})$ (Theorem 1, Eq. (12)). -/
noncomputable def taylorEntropyApprox (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) (K : κ → Matrix ι ι ℝ) (C : ℕ) (m : ℝ) : ℝ :=
  -Real.log m + (harmonic (C - 1) : ℝ) -
    m * ∑ a ∈ Finset.Icc 1 (C - 1),
      (taylorMomentTerm p w K m (a + 1) / (a : ℝ)) * (Nat.choose (C - 1) a : ℝ)

/-- Definitional unfolding of `taylorEntropyApprox`. -/
theorem taylorEntropyApprox_def (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) (K : κ → Matrix ι ι ℝ) (C : ℕ) (m : ℝ) :
    taylorEntropyApprox p w K C m =
      -Real.log m + (harmonic (C - 1) : ℝ) -
        m * ∑ a ∈ Finset.Icc 1 (C - 1),
          (taylorMomentTerm p w K m (a + 1) / (a : ℝ)) * (Nat.choose (C - 1) a : ℝ) := rfl

/-- At $C = 1$, $\bar{h}_{1, m}^{\mathrm{Taylor}}(\mathbf{X}) = -\ln m$. -/
@[simp, grind =]
theorem taylorEntropyApprox_one (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) (K : κ → Matrix ι ι ℝ) (m : ℝ) :
    taylorEntropyApprox p w K 1 m = -Real.log m := by
  simp [taylorEntropyApprox_def]

/-- **Theorem 1** (`\label{taylortheo}`, Eq. (11)–(13), Appendix C, Eq. (43)–(44)):
evaluating Corollary 1 (`polyEntropyApprox`) at the Taylor polynomial coefficients
`taylorPolyCoeff C m` produces the closed-form approximation `taylorEntropyApprox p w K C m`. -/
theorem polyEntropyApprox_taylorPolyCoeff_eq_taylorEntropyApprox (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef)
    {C : ℕ} (hC : 1 ≤ C) {m : ℝ} (hm : m ≠ 0) :
    polyEntropyApprox p w K C (taylorPolyCoeff C m) m = taylorEntropyApprox p w K C m := by
  rw [polyEntropyApprox_def, taylorEntropyApprox_def]
  have hsplit :
      ∑ a ∈ Finset.Icc 1 C, taylorPolyCoeff C m a * mixturePowerIntegralSum p w K a =
        taylorPolyCoeff C m 1 * mixturePowerIntegralSum p w K 1 +
          ∑ a ∈ Finset.Icc 1 (C - 1),
            taylorPolyCoeff C m (a + 1) * mixturePowerIntegralSum p w K (a + 1) := by
    rw [sum_Icc_one_eq_sum_range, sum_Icc_one_eq_sum_range]
    obtain ⟨C', rfl⟩ := Nat.exists_eq_add_of_le' hC
    rw [Finset.sum_range_succ', add_comm]
    simp [Nat.add_assoc]
  have hsum :
      ∑ a ∈ Finset.Icc 1 (C - 1),
          taylorPolyCoeff C m (a + 1) * mixturePowerIntegralSum p w K (a + 1) =
        -m * ∑ a ∈ Finset.Icc 1 (C - 1),
          (taylorMomentTerm p w K m (a + 1) / (a : ℝ)) * (Nat.choose (C - 1) a : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    rw [taylorPolyCoeff_of_ne_one C m (by omega), taylorMomentTerm_def]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    rw [pow_succ (-1 : ℝ) (a + 1), pow_succ m a]
    field_simp [hm]
  rw [hsplit, taylorPolyCoeff_one, mixturePowerIntegralSum_one p w hK, mul_one, hsum]
  ring

/-- Bochner integrability of $\mathbf{x} \mapsto f_{\mathbf{X}}(\mathbf{x}) Z(\mathbf{x})^k$
for any $k \in \mathbb{N}$ when $m \ne 0$ and $\forall j, K_j \succ 0$. -/
theorem integrable_mul_taylorShift_pow (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef)
    {m : ℝ} (hm : m ≠ 0) (k : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦
      multivariateGaussianMixturePDFReal p w K x *
        (taylorShift m (multivariateGaussianMixturePDFReal p w K x)) ^ k) volume := by
  simp_rw [fun x ↦ mul_taylorShift_pow_eq_sum hm (multivariateGaussianMixturePDFReal p w K x) k]
  refine (integrable_finsetSum _ fun a ha ↦ ?_).const_mul (-m)
  have ha_pos : 0 < a := Nat.pos_of_ne_zero (by have := (Finset.mem_Icc.mp ha).1; omega)
  simp_rw [mul_div_assoc']
  exact ((integrable_multivariateGaussianMixturePDFReal_pow p w hK ha_pos).const_mul _).div_const _

/-- Bochner integrability of $\mathbf{x} \mapsto f_{\mathbf{X}}(\mathbf{x}) Z(\mathbf{x})^k / k$
for any $k \in \mathbb{N}$ when $m \ne 0$ and $\forall j, K_j \succ 0$. -/
theorem integrable_mul_taylorShift_pow_div (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef)
    {m : ℝ} (hm : m ≠ 0) (k : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦
      multivariateGaussianMixturePDFReal p w K x *
        (taylorShift m (multivariateGaussianMixturePDFReal p w K x)) ^ k / (k : ℝ)) volume :=
  (integrable_mul_taylorShift_pow p w hK hm k).div_const (k : ℝ)

/-- Integral representation of $\bar{h}_{C, m}^{\mathrm{Taylor}}(\mathbf{X})$ as $-\ln m$ plus the
integral of the truncated logarithm Taylor expansion (Section 2.2, Eq. (4) & Eq. (10)). -/
theorem taylorEntropyApprox_eq_neg_log_add_sum_integral (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef)
    {C : ℕ} (hC : 1 ≤ C) {m : ℝ} (hm : m ≠ 0) :
    taylorEntropyApprox p w K C m =
      -Real.log m + ∑ k ∈ Finset.Icc 1 (C - 1),
        ∫ x : EuclideanSpace ℝ ι,
          multivariateGaussianMixturePDFReal p w K x *
            (taylorShift m (multivariateGaussianMixturePDFReal p w K x)) ^ k / (k : ℝ) := by
  set f := multivariateGaussianMixturePDFReal p w K
  have hint_pow : ∀ a ∈ Finset.Icc 1 C,
      Integrable (fun x : EuclideanSpace ℝ ι ↦ taylorPolyCoeff C m a * (f x) ^ a) volume :=
    fun a ha ↦ by
      have ha_pos : 0 < a := Nat.pos_of_ne_zero (by have := (Finset.mem_Icc.mp ha).1; omega)
      exact (integrable_multivariateGaussianMixturePDFReal_pow p w hK ha_pos).const_mul _
  rw [← polyEntropyApprox_taylorPolyCoeff_eq_taylorEntropyApprox p w hK hC hm,
    ← polyIntegralEntropyApprox_eq_polyEntropyApprox p w hK, polyIntegralEntropyApprox_def]
  congr 1
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ hint_pow]
  simp_rw [← sum_taylorShift_pow_div_eq_sum_taylorPolyCoeff hm _ C]
  exact integral_finsetSum _ fun k _ ↦ integrable_mul_taylorShift_pow_div p w hK hm k

/-- Closed-form integral of the $k$-th Taylor power $\int f_{\mathbf{X}} Z^k \, \mathrm{d}\mathbf{x}
= -m \sum_{a=0}^{k} \binom{k}{a} B_{a+1}$ (used in Section 2.2, Eq. (14)). -/
theorem integral_mul_taylorShift_pow_eq_sum_taylorMomentTerm (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef)
    {m : ℝ} (hm : m ≠ 0) (k : ℕ) :
    ∫ x : EuclideanSpace ℝ ι,
        multivariateGaussianMixturePDFReal p w K x *
          (taylorShift m (multivariateGaussianMixturePDFReal p w K x)) ^ k =
      -m * ∑ a ∈ Finset.range (k + 1),
        (Nat.choose k a : ℝ) * taylorMomentTerm p w K m (a + 1) := by
  set f := multivariateGaussianMixturePDFReal p w K
  have hpt : ∀ x : EuclideanSpace ℝ ι,
      f x * (taylorShift m (f x)) ^ k =
        -m * ∑ a ∈ Finset.range (k + 1),
          ((Nat.choose k a : ℝ) * ((-1 : ℝ) ^ (a + 1) / m ^ (a + 1))) * (f x) ^ (a + 1) := by
    intro x
    rw [mul_taylorShift_pow_eq_sum hm (f x) k, sum_Icc_one_eq_sum_range]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Nat.add_sub_cancel]
    ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_finsetSum _ fun a _ ↦
    (integrable_multivariateGaussianMixturePDFReal_pow p w hK (Nat.succ_pos a)).const_mul _]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_const_mul, integral_multivariateGaussianMixturePDFReal_pow p w hK (Nat.succ_pos a),
    taylorMomentTerm_def, mul_assoc]

/-- Finite-$C$ unswapped double-sum representation of $\bar{h}_{C, m}^{\mathrm{Taylor}}(\mathbf{X})$
(corresponding to the first $C - 1$ terms of Eq. (14) before exchanging the $k$ and $a$ sums). -/
theorem taylorEntropyApprox_eq_neg_log_sub_double_sum (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef)
    {C : ℕ} (hC : 1 ≤ C) {m : ℝ} (hm : m ≠ 0) :
    taylorEntropyApprox p w K C m =
      -Real.log m - m * ∑ k ∈ Finset.Icc 1 (C - 1),
        ∑ a ∈ Finset.range (k + 1),
          (taylorMomentTerm p w K m (a + 1) / (k : ℝ)) * (Nat.choose k a : ℝ) := by
  rw [taylorEntropyApprox_eq_neg_log_add_sum_integral p w hK hC hm, sub_eq_add_neg,
    ← neg_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_div, integral_mul_taylorShift_pow_eq_sum_taylorMomentTerm p w hK hm k,
    div_eq_mul_inv, mul_comm _ (k : ℝ)⁻¹, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- Step increment $\bar{h}_{C+1, m}^{\mathrm{Taylor}}(\mathbf{X}) -
\bar{h}_{C, m}^{\mathrm{Taylor}}(\mathbf{X}) = \int f_{\mathbf{X}} Z^C / C \, \mathrm{d}\mathbf{x}$
for $C \ge 1$ and $m \ne 0$. -/
theorem taylorEntropyApprox_succ_sub (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef)
    {C : ℕ} (hC : 1 ≤ C) {m : ℝ} (hm : m ≠ 0) :
    taylorEntropyApprox p w K (C + 1) m - taylorEntropyApprox p w K C m =
      ∫ x : EuclideanSpace ℝ ι,
        multivariateGaussianMixturePDFReal p w K x *
          (taylorShift m (multivariateGaussianMixturePDFReal p w K x)) ^ C / (C : ℝ) := by
  rw [taylorEntropyApprox_eq_neg_log_add_sum_integral p w hK (by omega) hm,
    taylorEntropyApprox_eq_neg_log_add_sum_integral p w hK hC hm]
  simp only [Nat.add_sub_cancel]
  obtain ⟨C', rfl⟩ := Nat.exists_eq_add_of_le' hC
  rw [sum_Icc_one_eq_sum_range, sum_Icc_one_eq_sum_range]
  simp only [Nat.add_sub_cancel, Finset.sum_range_succ]
  ring

/-- One-step monotonicity $\bar{h}_{C, m}^{\mathrm{Taylor}}(\mathbf{X}) \le
\bar{h}_{C+1, m}^{\mathrm{Taylor}}(\mathbf{X})$ whenever $0 < m$ and $f_{\mathbf{X}} \le m$
(Section 1.3, line 214). -/
theorem taylorEntropyApprox_le_succ (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef)
    {C : ℕ} (hC : 1 ≤ C) {m : ℝ} (hm : 0 < m)
    (hfm : ∀ x : EuclideanSpace ℝ ι, multivariateGaussianMixturePDFReal p w K x ≤ m) :
    taylorEntropyApprox p w K C m ≤ taylorEntropyApprox p w K (C + 1) m := by
  rw [← sub_nonneg, taylorEntropyApprox_succ_sub p w hK hC hm.ne']
  exact integral_nonneg fun x ↦
    mul_taylorShift_pow_div_nonneg hm (multivariateGaussianMixturePDFReal_nonneg p w K x)
      (hfm x) C

/-- Monotonicity of $\bar{h}_{C, m}^{\mathrm{Taylor}}(\mathbf{X})$ in the truncation order
$1 \le C_1 \le C_2$ whenever $0 < m$ and $f_{\mathbf{X}} \le m$ (Section 1.3, line 215). -/
theorem taylorEntropyApprox_mono (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef)
    {C₁ C₂ : ℕ} (hC₁ : 1 ≤ C₁) (hC : C₁ ≤ C₂) {m : ℝ} (hm : 0 < m)
    (hfm : ∀ x : EuclideanSpace ℝ ι, multivariateGaussianMixturePDFReal p w K x ≤ m) :
    taylorEntropyApprox p w K C₁ m ≤ taylorEntropyApprox p w K C₂ m := by
  induction C₂, hC using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    exact ih.trans (taylorEntropyApprox_le_succ p w hK (le_trans hC₁ hk) hm hfm)

/-- Exact residual identity between $h(\mathbf{X})$ and
$\bar{h}_{C, m}^{\mathrm{Taylor}}(\mathbf{X})$ in terms of the logarithm Taylor remainder. -/
theorem shannonDiffEntropy_sub_taylorEntropyApprox (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef)
    {C : ℕ} (hC : 1 ≤ C) {m : ℝ} (hm : 0 < m) :
    InformationTheory.shannonDiffEntropy (multivariateGaussianMixturePDFReal p w K) -
        taylorEntropyApprox p w K C m =
      ∫ x : EuclideanSpace ℝ ι,
        (-multivariateGaussianMixturePDFReal p w K x *
            Real.log (multivariateGaussianMixturePDFReal p w K x / m) -
          ∑ k ∈ Finset.Icc 1 (C - 1),
            multivariateGaussianMixturePDFReal p w K x *
              (taylorShift m (multivariateGaussianMixturePDFReal p w K x)) ^ k / (k : ℝ)) := by
  rw [← polyEntropyApprox_taylorPolyCoeff_eq_taylorEntropyApprox p w hK hC hm.ne',
    shannonDiffEntropy_sub_polyEntropyApprox p w hK C (taylorPolyCoeff C m) hm]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [sum_taylorShift_pow_div_eq_sum_taylorPolyCoeff hm.ne']

/-- **Analytic lower-bound theorem (Section 1.3, line 215 & Section 2.2, line 312)**:
whenever $0 < m$ and $f_{\mathbf{X}}(\mathbf{x}) \le m$ for all $\mathbf{x} \in \mathbb{R}^n$,
$\bar{h}_{C, m}^{\mathrm{Taylor}}(\mathbf{X}) \le h(\mathbf{X})$ for every truncation order
$C \ge 1$. -/
theorem taylorEntropyApprox_le_shannonDiffEntropy (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef)
    {C : ℕ} (hC : 1 ≤ C) {m : ℝ} (hm : 0 < m)
    (hfm : ∀ x : EuclideanSpace ℝ ι, multivariateGaussianMixturePDFReal p w K x ≤ m) :
    taylorEntropyApprox p w K C m ≤
      InformationTheory.shannonDiffEntropy (multivariateGaussianMixturePDFReal p w K) := by
  rw [← sub_nonneg, shannonDiffEntropy_sub_taylorEntropyApprox p w hK hC hm]
  refine integral_nonneg fun x ↦ sub_nonneg.mpr ?_
  exact sum_taylorShift_pow_div_le_neg_mul_log hm
    (multivariateGaussianMixturePDFReal_nonneg p w K x) (hfm x) C

private lemma sum_abs_taylorShift_pow_div_le {m M y : ℝ} (hm : 0 < m) (hM2 : M < 2 * m)
    (hy₀ : 0 ≤ y) (hyM : y ≤ M) (N : ℕ) :
    ∑ k ∈ Finset.range N, y * |taylorShift m y| ^ (k + 1) / ((k : ℝ) + 1) ≤
      |y * Real.log (y / m)| + y * (-Real.log (1 - max 0 (M / m - 1))) := by
  set ρ : ℝ := max 0 (M / m - 1)
  have hρ0 : 0 ≤ ρ := le_max_left _ _
  have hρ1 : ρ < 1 := by
    refine max_lt zero_lt_one ?_
    rw [sub_lt_iff_lt_add, show (1 : ℝ) + 1 = 2 by norm_num, div_lt_iff₀ hm]
    linarith
  have hlogρ : 0 ≤ -Real.log (1 - ρ) := by
    rw [neg_nonneg]
    exact Real.log_nonpos (by linarith) (by linarith)
  rcases le_or_gt y m with hym | hmy
  · have hZ : 0 ≤ taylorShift m y := taylorShift_nonneg hm hym
    have hsum_le :
        ∑ k ∈ Finset.range N, y * |taylorShift m y| ^ (k + 1) / ((k : ℝ) + 1) ≤
          -y * Real.log (y / m) := by
      have h := sum_taylorShift_pow_div_le_neg_mul_log hm hy₀ hym (N + 1)
      rw [Nat.add_sub_cancel, sum_Icc_one_eq_sum_range] at h
      simpa [abs_of_nonneg hZ, Nat.cast_add, Nat.cast_one] using h
    have habs : -y * Real.log (y / m) ≤ |y * Real.log (y / m)| := by
      rw [neg_mul]; exact neg_le_abs _
    have hmul : 0 ≤ y * (-Real.log (1 - ρ)) := mul_nonneg hy₀ hlogρ
    linarith
  · have hZ_neg : taylorShift m y < 0 := by
      rw [taylorShift_def, sub_neg, one_lt_div hm]
      exact hmy
    have hZ_le : |taylorShift m y| ≤ ρ := by
      rw [abs_of_neg hZ_neg, taylorShift_def, neg_sub]
      exact le_trans (sub_le_sub_right (div_le_div_of_nonneg_right hyM hm.le) 1) (le_max_right _ _)
    have hstep :
        ∑ k ∈ Finset.range N, y * |taylorShift m y| ^ (k + 1) / ((k : ℝ) + 1) ≤
          y * ∑ k ∈ Finset.range N, ρ ^ (k + 1) / ((k : ℝ) + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hy₀
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hZ_le _) (by positivity)
    have hρ_abs : |ρ| < 1 := by rw [abs_of_nonneg hρ0]; exact hρ1
    have hhas := Real.hasSum_pow_div_log_of_abs_lt_one hρ_abs
    have hρ_sum :
        ∑ k ∈ Finset.range N, ρ ^ (k + 1) / ((k : ℝ) + 1) ≤ -Real.log (1 - ρ) := by
      simpa [hhas.tsum_eq] using
        hhas.summable.sum_le_tsum (Finset.range N) (fun k _ ↦ by positivity)
    have hle :
        y * ∑ k ∈ Finset.range N, ρ ^ (k + 1) / ((k : ℝ) + 1) ≤
          y * (-Real.log (1 - ρ)) := mul_le_mul_of_nonneg_left hρ_sum hy₀
    linarith [abs_nonneg (y * Real.log (y / m))]

private lemma integrable_taylor_dom (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef)
    {m : ℝ} (hm : 0 < m) (ρ : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦
      |multivariateGaussianMixturePDFReal p w K x *
          Real.log (multivariateGaussianMixturePDFReal p w K x / m)| +
        multivariateGaussianMixturePDFReal p w K x * (-Real.log (1 - ρ))) volume := by
  set f := multivariateGaussianMixturePDFReal p w K
  have hf := isProbabilityDensity_multivariateGaussianMixturePDFReal p w hK
  have hlog := integrable_multivariateGaussianMixturePDFReal_mul_log p w hK
  have hflog_eq :
      (fun x ↦ f x * Real.log (f x / m)) = fun x ↦ f x * Real.log (f x) - Real.log m * f x := by
    ext x
    have hfx : 0 ≤ f x := hf.nonneg x
    rcases hfx.eq_or_lt with h0 | hpos
    · rw [← h0]; ring
    · rw [Real.log_div hpos.ne' hm.ne']; ring
  have hflog_int : Integrable (fun x ↦ f x * Real.log (f x / m)) volume := by
    rw [hflog_eq]
    exact hlog.sub (hf.integrable.const_mul (Real.log m))
  have habs_int : Integrable (fun x ↦ |f x * Real.log (f x / m)|) volume := by
    simpa [Real.norm_eq_abs] using hflog_int.norm
  exact habs_int.add (hf.integrable.mul_const (-Real.log (1 - ρ)))

private lemma norm_mul_taylorShift_pow_div {y z : ℝ} (hy : 0 ≤ y) (k : ℕ) :
    ‖y * z ^ (k + 1) / ((k : ℝ) + 1)‖ = y * |z| ^ (k + 1) / ((k : ℝ) + 1) := by
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_nonneg hy,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]

/-- Convergence of the Taylor differential entropy approximation
$\lim_{C \to \infty} \bar{h}_{C, m}^{\mathrm{Taylor}}(\mathbf{X}) = h(\mathbf{X})$ on the full
strict radius of convergence $f_{\mathbf{X}}(\mathbf{x}) \le M < 2 m$ (Section 2.2, line 287). -/
theorem tendsto_taylorEntropyApprox_shannonDiffEntropy_of_lt_two_mul (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef)
    {m : ℝ} (hm : 0 < m)
    (hfm : ∃ M < 2 * m, ∀ x : EuclideanSpace ℝ ι, multivariateGaussianMixturePDFReal p w K x ≤ M) :
    Tendsto (fun C : ℕ ↦ taylorEntropyApprox p w K C m) atTop
      (𝓝 (InformationTheory.shannonDiffEntropy (multivariateGaussianMixturePDFReal p w K))) := by
  obtain ⟨M, hM2, hM⟩ := hfm
  set f := multivariateGaussianMixturePDFReal p w K
  have hf := isProbabilityDensity_multivariateGaussianMixturePDFReal p w hK
  have hlog := integrable_multivariateGaussianMixturePDFReal_mul_log p w hK
  let ρ : ℝ := max 0 (M / m - 1)
  let F : ℕ → EuclideanSpace ℝ ι → ℝ := fun C x ↦
    ∑ k ∈ Finset.Icc 1 (C - 1), f x * (taylorShift m (f x)) ^ k / (k : ℝ)
  let g : EuclideanSpace ℝ ι → ℝ := fun x ↦ -f x * Real.log (f x / m)
  let gdom : EuclideanSpace ℝ ι → ℝ :=
    fun x ↦ |f x * Real.log (f x / m)| + f x * (-Real.log (1 - ρ))
  have hgdom_int : Integrable gdom volume := integrable_taylor_dom p w hK hm ρ
  have hF_meas : ∀ C, AEStronglyMeasurable (F C) volume := fun C ↦
    (integrable_finsetSum _ fun k _ ↦
      integrable_mul_taylorShift_pow_div p w hK hm.ne' k).aestronglyMeasurable
  have hF_bound : ∀ C, ∀ᵐ x ∂volume, ‖F C x‖ ≤ gdom x := fun C ↦
    Eventually.of_forall fun x ↦ by
      have hfx : 0 ≤ f x := hf.nonneg x
      have hre :
          F C x = ∑ k ∈ Finset.range (C - 1),
            f x * (taylorShift m (f x)) ^ (k + 1) / ((k : ℝ) + 1) := by
        dsimp [F]
        rw [sum_Icc_one_eq_sum_range]
        push_cast
        rfl
      rw [hre]
      refine (norm_sum_le _ _).trans ?_
      simp_rw [norm_mul_taylorShift_pow_div hfx]
      exact sum_abs_taylorShift_pow_div_le hm hM2 hfx (hM x) (C - 1)
  have hF_lim : ∀ᵐ x ∂volume, Tendsto (fun C ↦ F C x) atTop (𝓝 (g x)) :=
    Eventually.of_forall fun x ↦
      tendsto_sum_taylorShift_pow_div hm (hf.nonneg x) (lt_of_le_of_lt (hM x) hM2)
  have hint_lim := tendsto_integral_of_dominated_convergence gdom hF_meas hgdom_int hF_bound hF_lim
  have hhead : Tendsto (fun C : ℕ ↦ -Real.log m + ∫ x, F C x) atTop
      (𝓝 (InformationTheory.shannonDiffEntropy f)) := by
    have hent : InformationTheory.shannonDiffEntropy f = -Real.log m + ∫ x, g x := by
      rw [shannonDiffEntropy_eq_neg_log_sub_integral hf hlog hm, sub_eq_add_neg, ← integral_neg]
      congr 1; exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp [g]; ring)
    rw [hent]
    exact tendsto_const_nhds.add hint_lim
  refine hhead.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with C hC
  rw [taylorEntropyApprox_eq_neg_log_add_sum_integral p w hK hC hm.ne',
    ← integral_finsetSum _ fun k _ ↦ integrable_mul_taylorShift_pow_div p w hK hm.ne' k]

/-- Convergence of the Taylor differential entropy approximation
$\lim_{C \to \infty} \bar{h}_{C, m}^{\mathrm{Taylor}}(\mathbf{X}) = h(\mathbf{X})$ whenever
$0 < m$ and $f_{\mathbf{X}}(\mathbf{x}) \le m$ for all $\mathbf{x} \in \mathbb{R}^n$. -/
theorem tendsto_taylorEntropyApprox_shannonDiffEntropy (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef)
    {m : ℝ} (hm : 0 < m)
    (hfm : ∀ x : EuclideanSpace ℝ ι, multivariateGaussianMixturePDFReal p w K x ≤ m) :
    Tendsto (fun C : ℕ ↦ taylorEntropyApprox p w K C m) atTop
      (𝓝 (InformationTheory.shannonDiffEntropy (multivariateGaussianMixturePDFReal p w K))) :=
  tendsto_taylorEntropyApprox_shannonDiffEntropy_of_lt_two_mul p w hK hm ⟨m, by linarith, hfm⟩

/-- **Section 2.2, Eq. (14)** in `HasSum` form on the full strict radius of convergence: the
infinite series of Taylor moment sums converges to $h(\mathbf{X}) + \ln m$ whenever $0 < m$ and
$f_{\mathbf{X}} \le M < 2 m$ (Section 2.2, line 287). -/
theorem hasSum_taylorMomentTerm_shannonDiffEntropy_of_lt_two_mul (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef)
    {m : ℝ} (hm : 0 < m)
    (hfm : ∃ M < 2 * m, ∀ x : EuclideanSpace ℝ ι, multivariateGaussianMixturePDFReal p w K x ≤ M) :
    HasSum (fun k : ℕ ↦
      -m * ∑ a ∈ Finset.range (k + 2),
        (taylorMomentTerm p w K m (a + 1) / ((k : ℝ) + 1)) * (Nat.choose (k + 1) a : ℝ))
      (InformationTheory.shannonDiffEntropy (multivariateGaussianMixturePDFReal p w K) +
        Real.log m) := by
  obtain ⟨M, hM2, hM⟩ := hfm
  set f := multivariateGaussianMixturePDFReal p w K
  have hf := isProbabilityDensity_multivariateGaussianMixturePDFReal p w hK
  let ρ : ℝ := max 0 (M / m - 1)
  let gdom : EuclideanSpace ℝ ι → ℝ :=
    fun x ↦ |f x * Real.log (f x / m)| + f x * (-Real.log (1 - ρ))
  have hgdom_int : Integrable gdom volume := integrable_taylor_dom p w hK hm ρ
  let u : ℕ → ℝ := fun k ↦
    -m * ∑ a ∈ Finset.range (k + 2),
      (taylorMomentTerm p w K m (a + 1) / ((k : ℝ) + 1)) * (Nat.choose (k + 1) a : ℝ)
  let v : ℕ → ℝ := fun k ↦
    ∫ x : EuclideanSpace ℝ ι, f x * |taylorShift m (f x)| ^ (k + 1) / ((k : ℝ) + 1)
  have hu_eq : ∀ k : ℕ,
      u k = ∫ x : EuclideanSpace ℝ ι,
        f x * (taylorShift m (f x)) ^ (k + 1) / ((k : ℝ) + 1) := fun k ↦ by
    rw [integral_div, integral_mul_taylorShift_pow_eq_sum_taylorMomentTerm p w hK hm.ne' (k + 1)]
    dsimp [u]
    rw [div_eq_mul_inv, mul_comm _ ((k : ℝ) + 1)⁻¹, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  have hv_int : ∀ k : ℕ,
      Integrable (fun x : EuclideanSpace ℝ ι ↦
        f x * |taylorShift m (f x)| ^ (k + 1) / ((k : ℝ) + 1)) volume := fun k ↦ by
    have hnorm := (integrable_mul_taylorShift_pow_div p w hK hm.ne' (k + 1)).norm
    refine hnorm.congr (Eventually.of_forall fun x ↦ ?_)
    simpa [Nat.cast_add, Nat.cast_one] using
      norm_mul_taylorShift_pow_div (z := taylorShift m (f x)) (hf.nonneg x) k
  have hv_nonneg : ∀ k : ℕ, 0 ≤ v k := fun k ↦
    integral_nonneg fun x ↦ by have := hf.nonneg x; positivity
  have hu_norm_le : ∀ k : ℕ, ‖u k‖ ≤ v k := fun k ↦ by
    rw [hu_eq k]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    exact norm_mul_taylorShift_pow_div (hf.nonneg x) k
  have hv_sum : Summable v := by
    refine summable_of_sum_range_le (c := ∫ x, gdom x) hv_nonneg fun N ↦ ?_
    rw [← integral_finsetSum _ fun k _ ↦ hv_int k]
    exact integral_mono (integrable_finsetSum _ fun k _ ↦ hv_int k) hgdom_int fun x ↦
      sum_abs_taylorShift_pow_div_le hm hM2 (hf.nonneg x) (hM x) N
  have hu_sum : Summable u := Summable.of_norm_bounded hv_sum hu_norm_le
  rw [hu_sum.hasSum_iff_tendsto_nat]
  have hpart : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, u k = taylorEntropyApprox p w K (N + 1) m + Real.log m := fun N ↦ by
    have hN1 : 1 ≤ N + 1 := by omega
    rw [taylorEntropyApprox_eq_neg_log_add_sum_integral p w hK hN1 hm.ne',
      Nat.add_sub_cancel, sum_Icc_one_eq_sum_range]
    have hsum_eq :
        ∑ k ∈ Finset.range N, u k =
          ∑ k ∈ Finset.range N, ∫ x : EuclideanSpace ℝ ι,
            f x * (taylorShift m (f x)) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hu_eq k, Nat.cast_add, Nat.cast_one]
    rw [hsum_eq]; ring
  simp_rw [hpart]
  exact ((tendsto_taylorEntropyApprox_shannonDiffEntropy_of_lt_two_mul p w hK hm ⟨M, hM2, hM⟩).comp
    (tendsto_add_atTop_nat 1)).add tendsto_const_nhds

/-- **Section 2.2, Eq. (14)** in `HasSum` form: the infinite series of Taylor moment sums
converges to $h(\mathbf{X}) + \ln m$ whenever $0 < m$ and $f_{\mathbf{X}} \le m$. -/
theorem hasSum_taylorMomentTerm_shannonDiffEntropy (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef)
    {m : ℝ} (hm : 0 < m)
    (hfm : ∀ x : EuclideanSpace ℝ ι, multivariateGaussianMixturePDFReal p w K x ≤ m) :
    HasSum (fun k : ℕ ↦
      -m * ∑ a ∈ Finset.range (k + 2),
        (taylorMomentTerm p w K m (a + 1) / ((k : ℝ) + 1)) * (Nat.choose (k + 1) a : ℝ))
      (InformationTheory.shannonDiffEntropy (multivariateGaussianMixturePDFReal p w K) +
        Real.log m) :=
  hasSum_taylorMomentTerm_shannonDiffEntropy_of_lt_two_mul p w hK hm ⟨m, by linarith, hfm⟩

/-- **Section 2.2, Eq. (14)** on the full strict radius of convergence: infinite series
representation of the Gaussian mixture differential entropy
$h(\mathbf{X}) = -\ln m - m \sum_{k=1}^{\infty} \sum_{a=0}^{k} \frac{B_{a+1}}{k} \binom{k}{a}$
whenever $0 < m$ and $f_{\mathbf{X}}(\mathbf{x}) \le M < 2 m$ (Section 2.2, line 287). -/
theorem shannonDiffEntropy_eq_neg_log_sub_tsum_of_lt_two_mul (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef)
    {m : ℝ} (hm : 0 < m)
    (hfm : ∃ M < 2 * m, ∀ x : EuclideanSpace ℝ ι, multivariateGaussianMixturePDFReal p w K x ≤ M) :
    InformationTheory.shannonDiffEntropy (multivariateGaussianMixturePDFReal p w K) =
      -Real.log m - m * ∑' k : ℕ, ∑ a ∈ Finset.range (k + 2),
        (taylorMomentTerm p w K m (a + 1) / ((k : ℝ) + 1)) * (Nat.choose (k + 1) a : ℝ) := by
  have hsum := hasSum_taylorMomentTerm_shannonDiffEntropy_of_lt_two_mul p w hK hm hfm
  have htsum := hsum.tsum_eq
  rw [tsum_mul_left] at htsum
  linarith

/-- **Section 2.2, Eq. (14)**: infinite series representation of the Gaussian mixture differential
entropy
$h(\mathbf{X}) = -\ln m - m \sum_{k=1}^{\infty} \sum_{a=0}^{k} \frac{B_{a+1}}{k} \binom{k}{a}$
whenever $0 < m$ and $f_{\mathbf{X}}(\mathbf{x}) \le m$ for all $\mathbf{x} \in \mathbb{R}^n$. -/
theorem shannonDiffEntropy_eq_neg_log_sub_tsum (p : StdSimplex ℝ≥0 κ)
    (w : κ → EuclideanSpace ℝ ι) {K : κ → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef)
    {m : ℝ} (hm : 0 < m)
    (hfm : ∀ x : EuclideanSpace ℝ ι, multivariateGaussianMixturePDFReal p w K x ≤ m) :
    InformationTheory.shannonDiffEntropy (multivariateGaussianMixturePDFReal p w K) =
      -Real.log m - m * ∑' k : ℕ, ∑ a ∈ Finset.range (k + 2),
        (taylorMomentTerm p w K m (a + 1) / ((k : ℝ) + 1)) * (Nat.choose (k + 1) a : ℝ) :=
  shannonDiffEntropy_eq_neg_log_sub_tsum_of_lt_two_mul p w hK hm ⟨m, by linarith, hfm⟩

end Papers.arxiv_2503_14047
