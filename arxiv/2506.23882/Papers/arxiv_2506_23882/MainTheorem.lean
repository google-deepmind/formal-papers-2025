module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Gao, Qiyu Yang, "An improved upper
   bound for the distribution of iterated Euler totient functions", arXiv:2506.23882 (v2),
   https://arxiv.org/abs/2506.23882. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23882.SieveSplitting
public import Papers.arxiv_2506_23882.TotientAbelRemark

/-!
# Main Improved Upper Bound for Iterated Euler Totient Functions

This module formalizes the main upper bound for the iterated-totient counting function
$\#\{1 \le n \le x : \varphi^{[k+1]}(n) \ge c n\}$ (`totientIterateGeCount k c x`), its
`Filter.atTop` asymptotic form, an intended-domain non-vacuity witness, and a necessity witness for
$c > 0$, corresponding to Theorem 1 of Pei Gao and Qiyu Yang, *An improved upper bound for the
distribution of iterated Euler totient functions* (`arXiv:2506.23882v2`), in Lean under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2506_23882.exists_card_filter_totient_iterate_ge_le`: unconditional upper bound
  for `totientIterateGeCount k c x` valid for all $c > 0$, $c_1 \le 1$,
  $x > \exp(\exp(\exp 1))$, and $k \ge 1$ (`GENERALIZES` the printed restrictions $c < 1/2$,
  $0 < c_1 \le 1$, and $1 \le k \le \log_2 x / \log_4 x$).
- `Papers.arxiv_2506_23882.exists_card_filter_totient_iterate_ge_le_atTop`: `Filter.atTop`
  corollary of `exists_card_filter_totient_iterate_ge_le`.
- `Papers.arxiv_2506_23882.exists_nonempty_totientIterateGeSet_intendedDomain`: concrete
  non-vacuity witness at $(c, c_1, x, k) = (1/4, 1/2, \exp^{[4]}(1), 1)$ satisfying all printed
  domain constraints and `3 ≤ totientIterateGeCount 1 (1 / 4) (Real.iterExp 4 1)`.
- `Papers.arxiv_2506_23882.not_thm2_of_c_nonpos`: sharpness witness showing that the upper bound
  fails at $k = 1$ for every $c \le 0$ and $c_1 > 0$.

## Source correspondence

`Eulertotient-v5.tex` (`arXiv:2506.23882v2`):
- Section 1.2 (Theorem 1, Eq. (1.10), `GENERALIZES` from $0 < c < 1/2$,
  $0 < c_1 \le 1$, and $1 \le k \le \log_2 x / \log_4 x$ to all $c > 0$, $c_1 \le 1$,
  $x > \exp(\exp(\exp 1))$, and $k \ge 1$):
  `Papers.arxiv_2506_23882.exists_card_filter_totient_iterate_ge_le`,
  `Papers.arxiv_2506_23882.exists_card_filter_totient_iterate_ge_le_atTop`.
- Section 1.2 & Section 2 (intended-domain non-vacuity and necessity of $c > 0$):
  `Papers.arxiv_2506_23882.exists_nonempty_totientIterateGeSet_intendedDomain`,
  `Papers.arxiv_2506_23882.not_thm2_of_c_nonpos`.
-/

public section

open Filter

namespace Papers.arxiv_2506_23882

section MainTheorem

private lemma iterExp_three_one_bounds {x : ℝ} (hx : Real.iterExp 3 1 < x) :
    3 ≤ x ∧ 1 < x ∧ 0 < x ∧ 1 < Real.log x ∧ 1 < Real.iterLog 3 x := by
  have hl3 : 1 < Real.iterLog 3 x := Real.lt_iterLog_of_iterExp_lt hx
  have h13 : Real.iterExp 1 1 < Real.iterExp 3 1 := by
    rw [show (3 : ℕ) = 1 + 2 by rfl, Real.iterExp_add]
    exact Real.iterExp_strictMono 1 (Real.lt_iterExp_self (m := 2) (by omega) 1)
  have hlog1 : 1 < Real.log x := by
    simpa only [Real.iterLog_one] using Real.lt_iterLog_of_iterExp_lt (h13.trans hx)
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp2 : (3 : ℝ) ≤ Real.iterExp 2 1 := by
    rw [Real.iterExp_succ, Real.iterExp_succ, Real.iterExp_zero]
    linarith [Real.add_one_le_exp (Real.exp 1)]
  have h23 : Real.iterExp 2 1 < Real.iterExp 3 1 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, Real.iterExp_add]
    exact Real.iterExp_strictMono 2 (Real.lt_iterExp_self (m := 1) le_rfl 1)
  have hx3 : 3 ≤ x := (hexp2.trans_lt (h23.trans hx)).le
  exact ⟨hx3, by linarith, by linarith, hlog1, hl3⟩

private lemma div_log_le_errTerm {c₁ x : ℝ} (hc₁_le : c₁ ≤ 1)
    (hx : Real.iterExp 3 1 < x) :
    x / Real.log x ≤
      x * Real.exp ((Real.iterLog 3 x) ^ 2) /
        ((Real.log x) ^ c₁ * (Real.iterLog 3 x) ^ 2) := by
  obtain ⟨_, _, hx_pos, hlog1, hl3⟩ := iterExp_three_one_bounds hx
  set u : ℝ := Real.iterLog 3 x
  have hlog_pos : 0 < Real.log x := by linarith
  have hu_sq_pos : 0 < u ^ 2 := by positivity
  have hlog_rpow_pos : 0 < (Real.log x) ^ c₁ := Real.rpow_pos_of_pos hlog_pos c₁
  have hlog_rpow_le : (Real.log x) ^ c₁ ≤ Real.log x :=
    (Real.rpow_le_rpow_of_exponent_le hlog1.le hc₁_le).trans_eq (Real.rpow_one _)
  have hu_exp : u ^ 2 ≤ Real.exp (u ^ 2) := by linarith [Real.add_one_le_exp (u ^ 2)]
  calc x / Real.log x
      = (x * u ^ 2) / (Real.log x * u ^ 2) := by
          field_simp [hu_sq_pos.ne', hlog_pos.ne']
    _ ≤ (x * Real.exp (u ^ 2)) / (Real.log x * u ^ 2) := by gcongr
    _ ≤ (x * Real.exp (u ^ 2)) / ((Real.log x) ^ c₁ * u ^ 2) := by gcongr

/-- Unconditional upper bound for the iterated Euler totient counting function
`totientIterateGeCount k c x`: for every `c > 0` and `c₁ ≤ 1`, there exists `C > 0` such that
for all `x > Real.iterExp 3 1` and all `k ≥ 1`,
`totientIterateGeCount k c x ≤`
`6 / ((k - 1)! * exp ((k - 1) * γ) * π ^ 2) * (x / (c * (iterLog 3 x) ^ (k + 1))) +`
`C * (x * exp ((iterLog 3 x) ^ 2) / ((log x) ^ c₁ * (iterLog 3 x) ^ 2))`. -/
theorem exists_card_filter_totient_iterate_ge_le {c c₁ : ℝ} (hc_pos : 0 < c)
    (hc₁_le : c₁ ≤ 1) :
    ∃ C > 0, ∀ x : ℝ, Real.iterExp 3 1 < x → ∀ k : ℕ, 1 ≤ k →
      (totientIterateGeCount k c x : ℝ) ≤
        6 / ((Nat.factorial (k - 1) : ℝ) *
            Real.exp (((k - 1 : ℕ) : ℝ) * Real.eulerMascheroniConstant) * Real.pi ^ 2) *
          (x / (c * (Real.iterLog 3 x) ^ (k + 1))) +
          C * (x * Real.exp ((Real.iterLog 3 x) ^ 2) /
            ((Real.log x) ^ c₁ * (Real.iterLog 3 x) ^ 2)) := by
  let K₀ : ℕ := Nat.log 2 ⌈1 / c⌉₊ + 1
  have hK₀ : (1 : ℝ) / 2 ^ K₀ < c := by
    have hceil : 1 / c ≤ (⌈1 / c⌉₊ : ℝ) := Nat.le_ceil (1 / c)
    have hlog_lt : ⌈1 / c⌉₊ < 2 ^ K₀ := Nat.lt_pow_succ_log_self (by norm_num) ⌈1 / c⌉₊
    have hpow_gt : 1 / c < (2 : ℝ) ^ K₀ := hceil.trans_lt (by exact_mod_cast hlog_lt)
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ K₀ := by positivity
    rw [div_lt_iff₀ hpow_pos]
    rw [div_lt_iff₀ hc_pos] at hpow_gt
    linarith
  obtain ⟨C₀, hC₀_pos, β, hβ_pos, hC₀_bd⟩ :=
    exists_card_filter_totient_iterate_ge_le_rpow_log hc_pos
  let A : ℝ :=
    c * (Nat.factorial K₀ : ℝ) * Real.exp ((K₀ : ℝ) * Real.eulerMascheroniConstant) *
      Real.pi ^ 2 / 6
  have hfacK₀_pos : (0 : ℝ) < (Nat.factorial K₀ : ℝ) := by
    exact_mod_cast Nat.factorial_pos K₀
  have hA_pos : 0 < A := by positivity [Real.pi_pos]
  have hlim := (Real.tendsto_iterLog_three_pow_div_log_rpow K₀ hβ_pos).eventually
    (gt_mem_nhds (by positivity : 0 < 1 / (C₀ * A)))
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp hlim
  let X₂ : ℝ := max (Real.iterExp 3 1) X₁
  let C : ℝ := max (1 / c) (Real.log X₂)
  have hC_pos : 0 < C := lt_max_of_lt_left (one_div_pos.mpr hc_pos)
  refine ⟨C, hC_pos, fun x hx k hk ↦ ?_⟩
  obtain ⟨hx3, _, hx_pos, hlog1, hl3⟩ := iterExp_three_one_bounds hx
  have hlog_pos : 0 < Real.log x := by linarith
  have hl3_pos : 0 < Real.iterLog 3 x := by linarith
  have hfac_pos : (0 : ℝ) < (Nat.factorial (k - 1) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (k - 1)
  let mainTerm : ℝ :=
    6 / ((Nat.factorial (k - 1) : ℝ) *
        Real.exp (((k - 1 : ℕ) : ℝ) * Real.eulerMascheroniConstant) * Real.pi ^ 2) *
      (x / (c * (Real.iterLog 3 x) ^ (k + 1)))
  let errTerm : ℝ :=
    x * Real.exp ((Real.iterLog 3 x) ^ 2) / ((Real.log x) ^ c₁ * (Real.iterLog 3 x) ^ 2)
  have hmain_nn : 0 ≤ mainTerm := by
    dsimp only [mainTerm]
    positivity [Real.pi_pos]
  have herr_cmp : x / Real.log x ≤ errTerm := div_log_le_errTerm hc₁_le hx
  by_cases hk0 : K₀ ≤ k
  · have hpow_le : (2 : ℝ) ^ K₀ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk0
    have h2k : (1 : ℝ) / 2 ^ k ≤ c :=
      (one_div_le_one_div_of_le (by positivity) hpow_le).trans hK₀.le
    have hinv : (totientIterateGeCount k c x : ℝ) ≤ 1 / c := by
      simpa only [totientIterateGeCount_def, totientIterateGeSet_def] using
        card_filter_totient_iterate_ge_le_inv hc_pos h2k x
    have h1_lt : 1 < x / Real.log x :=
      (one_lt_div hlog_pos).mpr (by linarith [Real.log_le_sub_one_of_pos hx_pos])
    calc (totientIterateGeCount k c x : ℝ)
        ≤ 1 / c := hinv
      _ = (1 / c) * 1 := (mul_one _).symm
      _ ≤ C * (x / Real.log x) := mul_le_mul (le_max_left _ _) h1_lt.le zero_le_one hC_pos.le
      _ ≤ C * errTerm := mul_le_mul_of_nonneg_left herr_cmp hC_pos.le
      _ ≤ mainTerm + C * errTerm := le_add_of_nonneg_left hmain_nn
  · have hk_lt : k < K₀ := not_le.mp hk0
    by_cases hx2 : X₂ ≤ x
    · have hX₁_le : X₁ ≤ x := (le_max_right _ _).trans hx2
      have hrat : (Real.iterLog 3 x) ^ K₀ / (Real.log x) ^ β < 1 / (C₀ * A) := hX₁ x hX₁_le
      have hrpow_pos : 0 < (Real.log x) ^ β := Real.rpow_pos_of_pos hlog_pos β
      have hl3K₀_pos : 0 < (Real.iterLog 3 x) ^ K₀ := pow_pos hl3_pos K₀
      have hmul_le : C₀ * (A * (Real.iterLog 3 x) ^ K₀) ≤ (Real.log x) ^ β := by
        have h1 : (Real.iterLog 3 x) ^ K₀ < (Real.log x) ^ β / (C₀ * A) := by
          rw [div_lt_div_iff₀ hrpow_pos (mul_pos hC₀_pos hA_pos)] at hrat
          exact (lt_div_iff₀ (mul_pos hC₀_pos hA_pos)).mpr (by linarith)
        have h2 : (C₀ * A) * (Real.iterLog 3 x) ^ K₀ < (Real.log x) ^ β :=
          (lt_div_iff₀' (mul_pos hC₀_pos hA_pos)).mp h1
        linarith
      have hC₀_dom : C₀ * x / (Real.log x) ^ β ≤ x / (A * (Real.iterLog 3 x) ^ K₀) := by
        rw [div_le_div_iff₀ hrpow_pos (mul_pos hA_pos hl3K₀_pos)]
        calc C₀ * x * (A * (Real.iterLog 3 x) ^ K₀)
            = x * (C₀ * (A * (Real.iterLog 3 x) ^ K₀)) := by ring
          _ ≤ x * (Real.log x) ^ β := mul_le_mul_of_nonneg_left hmul_le hx_pos.le
      have hkm1_le : k - 1 ≤ K₀ := by omega
      have hfac_le : (Nat.factorial (k - 1) : ℝ) ≤ (Nat.factorial K₀ : ℝ) := by
        exact_mod_cast Nat.factorial_le hkm1_le
      have hγ_pos : 0 < Real.eulerMascheroniConstant := by
        linarith [Real.one_half_lt_eulerMascheroniConstant]
      have hexp_le :
          Real.exp (((k - 1 : ℕ) : ℝ) * Real.eulerMascheroniConstant) ≤
            Real.exp ((K₀ : ℝ) * Real.eulerMascheroniConstant) :=
        Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hkm1_le) hγ_pos.le)
      have hl3_pow_le : (Real.iterLog 3 x) ^ (k + 1) ≤ (Real.iterLog 3 x) ^ K₀ :=
        pow_le_pow_right₀ hl3.le hk_lt
      have hden_pos :
          0 < ((Nat.factorial (k - 1) : ℝ) *
            Real.exp (((k - 1 : ℕ) : ℝ) * Real.eulerMascheroniConstant) * Real.pi ^ 2) *
            (c * (Real.iterLog 3 x) ^ (k + 1)) := by
        positivity [Real.pi_pos]
      have hden_le :
          ((Nat.factorial (k - 1) : ℝ) *
            Real.exp (((k - 1 : ℕ) : ℝ) * Real.eulerMascheroniConstant) * Real.pi ^ 2) *
            (c * (Real.iterLog 3 x) ^ (k + 1)) ≤
          6 * (A * (Real.iterLog 3 x) ^ K₀) := by
        have hA_eq :
            6 * (A * (Real.iterLog 3 x) ^ K₀) =
              ((Nat.factorial K₀ : ℝ) *
                Real.exp ((K₀ : ℝ) * Real.eulerMascheroniConstant) * Real.pi ^ 2) *
                (c * (Real.iterLog 3 x) ^ K₀) := by
          dsimp only [A]
          ring
        rw [hA_eq]
        gcongr
      have hA_dom : x / (A * (Real.iterLog 3 x) ^ K₀) ≤ mainTerm := by
        have hA_eq : x / (A * (Real.iterLog 3 x) ^ K₀) =
            (6 * x) / (6 * (A * (Real.iterLog 3 x) ^ K₀)) := by
          field_simp [(mul_pos hA_pos hl3K₀_pos).ne']
        have hmain_eq : mainTerm =
            (6 * x) / (((Nat.factorial (k - 1) : ℝ) *
              Real.exp (((k - 1 : ℕ) : ℝ) * Real.eulerMascheroniConstant) * Real.pi ^ 2) *
              (c * (Real.iterLog 3 x) ^ (k + 1))) := by
          dsimp only [mainTerm]
          ring
        rw [hA_eq, hmain_eq]
        exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
      have hrpow_bd : (totientIterateGeCount k c x : ℝ) ≤ C₀ * x / (Real.log x) ^ β := by
        simpa only [totientIterateGeCount_def, totientIterateGeSet_def] using
          hC₀_bd x hx3 k hk
      have herr_nn : 0 ≤ C * errTerm := mul_nonneg hC_pos.le (by positivity)
      exact (hrpow_bd.trans (hC₀_dom.trans hA_dom)).trans (le_add_of_nonneg_right herr_nn)
    · have hfl_le : (totientIterateGeCount k c x : ℝ) ≤ x :=
        (Nat.cast_le.mpr (totientIterateGeCount_le_floor k c x)).trans (Nat.floor_le hx_pos.le)
      have hlog_le : Real.log x ≤ Real.log X₂ := Real.log_le_log hx_pos (not_le.mp hx2).le
      have hlog_le_C : Real.log x ≤ C := hlog_le.trans (le_max_right _ _)
      calc (totientIterateGeCount k c x : ℝ)
          ≤ x := hfl_le
        _ = Real.log x * (x / Real.log x) := by field_simp [hlog_pos.ne']
        _ ≤ C * (x / Real.log x) := mul_le_mul_of_nonneg_right hlog_le_C (by positivity)
        _ ≤ C * errTerm := mul_le_mul_of_nonneg_left herr_cmp hC_pos.le
        _ ≤ mainTerm + C * errTerm := le_add_of_nonneg_left hmain_nn

/-- Asymptotic `Filter.atTop` form of `exists_card_filter_totient_iterate_ge_le`. -/
theorem exists_card_filter_totient_iterate_ge_le_atTop {c c₁ : ℝ} (hc_pos : 0 < c)
    (hc₁_le : c₁ ≤ 1) :
    ∃ C > 0, ∀ᶠ x : ℝ in Filter.atTop, ∀ k : ℕ, 1 ≤ k →
      (totientIterateGeCount k c x : ℝ) ≤
        6 / ((Nat.factorial (k - 1) : ℝ) *
            Real.exp (((k - 1 : ℕ) : ℝ) * Real.eulerMascheroniConstant) * Real.pi ^ 2) *
          (x / (c * (Real.iterLog 3 x) ^ (k + 1))) +
          C * (x * Real.exp ((Real.iterLog 3 x) ^ 2) /
            ((Real.log x) ^ c₁ * (Real.iterLog 3 x) ^ 2)) := by
  obtain ⟨C, hC, hbd⟩ := exists_card_filter_totient_iterate_ge_le hc_pos hc₁_le
  exact ⟨C, hC, Filter.eventually_atTop.mpr ⟨Real.iterExp 3 1 + 1, fun x hx ↦
    hbd x (by linarith)⟩⟩

/-- Concrete non-vacuity witness on the intended parameter domain:
`c = 1 / 4`, `c₁ = 1 / 2`, `x = Real.iterExp 4 1`, and `k = 1` satisfy all domain constraints
`0 < c < 1 / 2`, `0 < c₁ ≤ 1`, `Real.iterExp 3 1 < x`, and `1 ≤ k ≤ iterLog 2 x / iterLog 4 x`,
with `3 ≤ totientIterateGeCount 1 (1 / 4) (Real.iterExp 4 1)` witnessed by `{4, 8, 16}`. -/
theorem exists_nonempty_totientIterateGeSet_intendedDomain :
    (0 < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) < 1 / 2) ∧
      (0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ 1) ∧
      Real.iterExp 3 1 < Real.iterExp 4 1 ∧
      (1 : ℕ) ≤ 1 ∧
      ((1 : ℕ) : ℝ) ≤ Real.iterLog 2 (Real.iterExp 4 1) / Real.iterLog 4 (Real.iterExp 4 1) ∧
      3 ≤ totientIterateGeCount 1 (1 / 4 : ℝ) (Real.iterExp 4 1) := by
  have h34 : Real.iterExp 3 1 < Real.iterExp 4 1 := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, Real.iterExp_add]
    exact Real.iterExp_strictMono 3 (Real.lt_iterExp_self (m := 1) le_rfl 1)
  have hlog_range :
      ((1 : ℕ) : ℝ) ≤ Real.iterLog 2 (Real.iterExp 4 1) / Real.iterLog 4 (Real.iterExp 4 1) := by
    simpa only [Nat.cast_one] using (one_lt_iterLog_two_div_iterLog_four h34).2.le
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h4_le : (4 : ℝ) ≤ Real.exp 2 := by
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul hexp1 hexp1 (by positivity) (by positivity)
      _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
  have hexp2 : (4 : ℝ) ≤ Real.iterExp 2 1 := by
    have h2_le : (2 : ℝ) ≤ Real.iterExp 1 1 := by
      rw [Real.iterExp_succ, Real.iterExp_zero]
      exact hexp1
    rw [Real.iterExp_succ]
    exact h4_le.trans (Real.exp_le_exp.mpr h2_le)
  have h16_le : (16 : ℝ) ≤ Real.iterExp 4 1 := by
    have h16_exp : (16 : ℝ) ≤ Real.exp 4 := by
      calc (16 : ℝ) = 4 * 4 := by norm_num
        _ ≤ Real.exp 2 * Real.exp 2 := mul_le_mul h4_le h4_le (by positivity) (by positivity)
        _ = Real.exp 4 := by rw [← Real.exp_add]; norm_num
    have h3_ge : (16 : ℝ) ≤ Real.iterExp 3 1 := by
      rw [Real.iterExp_succ]
      exact h16_exp.trans (Real.exp_le_exp.mpr hexp2)
    exact h3_ge.trans h34.le
  have hmem2 : 2 ^ 2 ∈ totientIterateGeSet 1 (1 / 4 : ℝ) (Real.iterExp 4 1) :=
    mem_totientIterateGeSet_two_pow (k := 1) (m := 2) le_rfl (by norm_num) (by linarith)
  have hmem3 : 2 ^ 3 ∈ totientIterateGeSet 1 (1 / 4 : ℝ) (Real.iterExp 4 1) :=
    mem_totientIterateGeSet_two_pow (k := 1) (m := 3) (by omega) (by norm_num) (by linarith)
  have hmem4 : 2 ^ 4 ∈ totientIterateGeSet 1 (1 / 4 : ℝ) (Real.iterExp 4 1) :=
    mem_totientIterateGeSet_two_pow (k := 1) (m := 4) (by omega) (by norm_num) (by linarith)
  have hsub : ({2 ^ 2, 2 ^ 3, 2 ^ 4} : Finset ℕ) ⊆
      totientIterateGeSet 1 (1 / 4 : ℝ) (Real.iterExp 4 1) := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl <;> assumption
  have hcard : 3 ≤ totientIterateGeCount 1 (1 / 4 : ℝ) (Real.iterExp 4 1) := by
    rw [totientIterateGeCount_def]
    exact (by decide : 3 ≤ ({2 ^ 2, 2 ^ 3, 2 ^ 4} : Finset ℕ).card).trans
      (Finset.card_le_card hsub)
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, h34, le_rfl, hlog_range, hcard⟩

/-- Necessity of `0 < c` for the iterated-totient upper bound: for any `c ≤ 0`, `c₁ > 0`, and
constants `C, x₀ : ℝ`, there exists `x ≥ x₀` with `Real.iterExp 3 1 < x` such that
`totientIterateGeCount 1 c x` exceeds the `k = 1` upper-bound expression. -/
theorem not_thm2_of_c_nonpos {c c₁ : ℝ} (hc : c ≤ 0) (hc₁ : 0 < c₁) (C x₀ : ℝ) :
    ∃ x ≥ x₀, Real.iterExp 3 1 < x ∧
      6 / Real.pi ^ 2 * (x / (c * (Real.iterLog 3 x) ^ 2)) +
        C * (x * Real.exp ((Real.iterLog 3 x) ^ 2) /
          ((Real.log x) ^ c₁ * (Real.iterLog 3 x) ^ 2)) <
        (totientIterateGeCount 1 c x : ℝ) := by
  obtain ⟨x, hx0, hx31, hlt⟩ :=
    not_card_filter_not_primorial_dvd_totient_le_exp_iterLog_sq hc₁ C x₀
  refine ⟨x, hx0, hx31, ?_⟩
  obtain ⟨_, _, hx_pos, _, _⟩ := iterExp_three_one_bounds hx31
  have hcount_eq : totientIterateGeCount 1 c x = ⌊x⌋₊ := by
    rw [totientIterateGeCount_def, totientIterateGeSet_def]
    have hfilt : (Finset.Icc 1 ⌊x⌋₊).filter
        (fun n : ℕ ↦ c * (n : ℝ) ≤ (Nat.totient^[1 + 1] n : ℝ)) = Finset.Icc 1 ⌊x⌋₊ := by
      refine Finset.filter_eq_self.mpr fun n _ ↦ ?_
      have hcn : c * (n : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (Nat.cast_nonneg n)
      exact hcn.trans (Nat.cast_nonneg _)
    rw [hfilt]
    simp
  have hcard_le :
      (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n ↦ ¬ primorial ⌊Real.exp ((Real.iterLog 3 x) ^ 2)⌋₊ ∣ n.totient)).card : ℝ) ≤
        (totientIterateGeCount 1 c x : ℝ) := by
    rw [hcount_eq]
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have hmain_nonpos : 6 / Real.pi ^ 2 * (x / (c * (Real.iterLog 3 x) ^ 2)) ≤ 0 := by
    have hdiv_nonpos : x / (c * (Real.iterLog 3 x) ^ 2) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos hx_pos.le
        (mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg _))
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hdiv_nonpos
  linarith

end MainTheorem

end Papers.arxiv_2506_23882
