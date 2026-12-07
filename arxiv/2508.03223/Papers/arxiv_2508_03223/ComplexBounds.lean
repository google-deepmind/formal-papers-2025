module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ming Li, Ao-Li Zhu, "Coefficient estimates
   for the class of q-starlike functions", arXiv:2508.03223 (v2),
   https://arxiv.org/abs/2508.03223v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03223.OmittedValue
public import PaperLib.Analysis.UnivalentFunctions.ClunieMethod

/-!
# Complex Coefficient Bounds on $S_\zeta^*(\alpha)$ and $S_q^*$

This module formalizes Section 5 of `arXiv:2508.03223v2` (*Coefficient estimates for the
$q$-starlike class*, Ming Li and Ao-Li Zhu) under standard Lean axioms:

1. **Clunie weights and complex ratios**: `zetaClunieWeight` (the weight $P(k)$), its real-part
   identity $P(k) = 4(1 - \alpha)(\mathrm{Re}[k]_\zeta - \alpha)$, `zetaRatio` (the ratio $Q(k)$),
   and the non-vanishing criterion $[k]_\zeta \ne 1$ when $\zeta \ne 0$, $\alpha \ge 0$, and
   $\mathrm{Re}[k - 1]_\zeta > \alpha$.
2. **Clunie recurrence on $S_\zeta^*(\alpha)$**: unconditional denominator-cleared inequality,
   sharp divided inequality under $[n]_\zeta \ne 1$, and explicit analytic counterexamples in
   $S_\zeta^*(\alpha)$ when $[n]_\zeta = 1$ at $\zeta = 0$ ($n = 2$) and at $\zeta = -1$ ($n = 3$).
3. **Inductive sum and product bounds on $S_\zeta^*(\alpha)$**: inductive Clunie sum bound and
   complex product coefficient bound for all $\alpha \in [0, 1)$, $\zeta \ne 0$, $|\zeta| \le 1$,
   together with a genuinely non-real complex witness $\zeta = \frac{1}{4}i$, $\alpha = \frac{1}{4}$
   and non-identity inhabitant $f(z) = z + \frac{1}{10} z^2 \in S_\zeta^*(\alpha)$.
4. **$q$-starlike specialization, strict non-attainment, and classical $q \to 1^-$ limit**:
   specialization to $S_q^*$ ($q \in (0, 1)$), strict inequality `<` for every $n \ge 2$ derived
   from the omitted-value obstruction `IsQStarlike.norm_deriv_zetaSchwarzMap_zero_lt_one`, and
   convergence of the product bound to Nevanlinna's bound $n$ as $q \to 1^-$.

## Main declarations

- `Papers.arxiv_2508_03223.zetaClunieWeight`, `Papers.arxiv_2508_03223.zetaClunieWeight_eq`,
  `Papers.arxiv_2508_03223.zetaRatio`, `Papers.arxiv_2508_03223.qInt_ne_one_of_re_gt`.
- `Papers.arxiv_2508_03223.IsZetaStarlikeOfOrder.mul_norm_taylorCoeffZero_sq_le`,
  `Papers.arxiv_2508_03223.IsZetaStarlikeOfOrder.norm_taylorCoeffZero_sq_le_div`,
  `Papers.arxiv_2508_03223.counterexample_clunie_div_zero`,
  `Papers.arxiv_2508_03223.counterexample_clunie_div_neg_one`.
- `Papers.arxiv_2508_03223.IsZetaStarlikeOfOrder.sum_zetaClunieWeight_div_le_prod`,
  `Papers.arxiv_2508_03223.IsZetaStarlikeOfOrder.norm_taylorCoeffZero_le_prod`,
  `Papers.arxiv_2508_03223.exists_nonreal_isZetaStarlikeOfOrder_nonid`.
- `Papers.arxiv_2508_03223.IsQStarlike.norm_taylorCoeffZero_le_prod`,
  `Papers.arxiv_2508_03223.IsQStarlike.norm_taylorCoeffZero_lt_prod`,
  `Papers.arxiv_2508_03223.not_exists_isQStarlike_norm_taylorCoeffZero_eq_prod`,
  `Papers.arxiv_2508_03223.tendsto_prod_qStarlike_bound_nhdsWithin_one`.

## Source correspondence

In `q_starlike_functions0809.tex` (`arXiv:2508.03223v2`):

- Section 5, Theorem 5.1 (`\label{main}`, lines 589–624):
  `IsZetaStarlikeOfOrder.mul_norm_taylorCoeffZero_sq_le`,
  `IsZetaStarlikeOfOrder.norm_taylorCoeffZero_sq_le_div`,
  `counterexample_clunie_div_zero`, `counterexample_clunie_div_neg_one`.
- Section 5, Theorem 5.2 (`\label{thm:sum}`, lines 627–658):
  `zetaClunieWeight`, `zetaRatio`, `qInt_ne_one_of_re_gt`,
  `IsZetaStarlikeOfOrder.sum_zetaClunieWeight_div_le_prod`.
- Section 5, Theorem 5.3 (`\label{comp}`, lines 661–666):
  `IsZetaStarlikeOfOrder.norm_taylorCoeffZero_le_prod`,
  `exists_nonreal_isZetaStarlikeOfOrder_nonid`.
- Section 5, Corollary 5.4 and Remark 10 (`\label{theorem:main}`, lines 670–682):
  `IsQStarlike.norm_taylorCoeffZero_le_prod`, `IsQStarlike.norm_taylorCoeffZero_lt_prod`,
  `not_exists_isQStarlike_norm_taylorCoeffZero_eq_prod`,
  `tendsto_prod_qStarlike_bound_nhdsWithin_one`.

## Formalization notes

See `Papers/arxiv_2508_03223/README.md` (`## Formalization Notes`) for the `[n]_ζ ≠ 1`
non-vanishing requirement in Theorem 5.1 (witnessed at `ζ = 0` and `ζ = -1`), the standing
`ζ ≠ 0` and `‖ζ‖ ≤ 1` hypotheses and modulus bars in Theorems 5.2–5.3, and strict
non-attainment (`<`) of the Corollary 5.4 product bound throughout $S_q^*$ on
`Metric.ball (0 : ℂ) 1`.
-/

public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2508_03223

private lemma icc_succ_eq_insert {a b : ℕ} (h : a ≤ b + 1) :
    Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

/-! ### 1. Clunie Weights and Complex Ratios -/

section WeightsAndRatios

/-- The Clunie weight $|(1 - 2\alpha) + [k]_\zeta|^2 - |[k]_\zeta - 1|^2$ appearing in the
$\zeta$-starlike coefficient recurrence. -/
noncomputable def zetaClunieWeight (ζ : ℂ) (α : ℝ) (k : ℕ) : ℝ :=
  ‖((1 - 2 * α : ℝ) : ℂ) + QAnalogue.qInt ζ k‖ ^ 2 - ‖QAnalogue.qInt ζ k - 1‖ ^ 2

/-- Function-level unfolding of `zetaClunieWeight`. -/
theorem zetaClunieWeight_def (ζ : ℂ) (α : ℝ) :
    zetaClunieWeight ζ α = fun k ↦
      ‖((1 - 2 * α : ℝ) : ℂ) + QAnalogue.qInt ζ k‖ ^ 2 - ‖QAnalogue.qInt ζ k - 1‖ ^ 2 := by
  ext k; rw [zetaClunieWeight]

/-- Pointwise evaluation formula for `zetaClunieWeight`. -/
@[simp, grind =]
theorem zetaClunieWeight_apply (ζ : ℂ) (α : ℝ) (k : ℕ) :
    zetaClunieWeight ζ α k =
      ‖((1 - 2 * α : ℝ) : ℂ) + QAnalogue.qInt ζ k‖ ^ 2 - ‖QAnalogue.qInt ζ k - 1‖ ^ 2 := by
  rw [zetaClunieWeight]

/-- Exact real-part factorization of `zetaClunieWeight`:
`zetaClunieWeight ζ α k = 4 * (1 - α) * ((QAnalogue.qInt ζ k).re - α)`. -/
theorem zetaClunieWeight_eq (ζ : ℂ) (α : ℝ) (k : ℕ) :
    zetaClunieWeight ζ α k = 4 * (1 - α) * ((QAnalogue.qInt ζ k).re - α) := by
  simp only [zetaClunieWeight_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im, one_re, one_im]
  ring

/-- Value of `zetaClunieWeight` at index `k = 1`: `zetaClunieWeight ζ α 1 = 4 * (1 - α) ^ 2`. -/
theorem zetaClunieWeight_one (ζ : ℂ) (α : ℝ) :
    zetaClunieWeight ζ α 1 = 4 * (1 - α) ^ 2 := by
  rw [zetaClunieWeight_eq, QAnalogue.qInt_one_right, one_re]; ring

/-- Positivity of `zetaClunieWeight ζ α k` whenever `α < 1` and `α < (QAnalogue.qInt ζ k).re`. -/
theorem zetaClunieWeight_pos {ζ : ℂ} {α : ℝ} {k : ℕ} (hα : α < 1)
    (hre : α < (QAnalogue.qInt ζ k).re) : 0 < zetaClunieWeight ζ α k := by
  rw [zetaClunieWeight_eq]; nlinarith

/-- Additive cancellation identity linking `zetaClunieWeight ζ α k` to
`‖(1 - 2 * α) + QAnalogue.qInt ζ k‖ ^ 2`. -/
theorem zetaClunieWeight_add_norm_sq (ζ : ℂ) (α : ℝ) (k : ℕ) :
    ‖QAnalogue.qInt ζ k - 1‖ ^ 2 + zetaClunieWeight ζ α k =
      ‖((1 - 2 * α : ℝ) : ℂ) + QAnalogue.qInt ζ k‖ ^ 2 := by
  rw [zetaClunieWeight_apply]; ring

/-- The complex coefficient ratio $\frac{(1 - 2\alpha) + [k - 1]_\zeta}{[k]_\zeta - 1}$
appearing in the product upper bound for $S_\zeta^*(\alpha)$. -/
noncomputable def zetaRatio (ζ : ℂ) (α : ℝ) (k : ℕ) : ℂ :=
  (((1 - 2 * α : ℝ) : ℂ) + QAnalogue.qInt ζ (k - 1)) / (QAnalogue.qInt ζ k - 1)

/-- Function-level unfolding of `zetaRatio`. -/
theorem zetaRatio_def (ζ : ℂ) (α : ℝ) :
    zetaRatio ζ α = fun k ↦
      (((1 - 2 * α : ℝ) : ℂ) + QAnalogue.qInt ζ (k - 1)) / (QAnalogue.qInt ζ k - 1) := by
  ext k; rw [zetaRatio]

/-- Pointwise evaluation formula for `zetaRatio`. -/
@[simp, grind =]
theorem zetaRatio_apply (ζ : ℂ) (α : ℝ) (k : ℕ) :
    zetaRatio ζ α k =
      (((1 - 2 * α : ℝ) : ℂ) + QAnalogue.qInt ζ (k - 1)) / (QAnalogue.qInt ζ k - 1) := by
  rw [zetaRatio]

/-- Base-case squared modulus identity at `k = 2`:
`‖zetaRatio ζ α 2‖ ^ 2 = zetaClunieWeight ζ α 1 / ‖QAnalogue.qInt ζ 2 - 1‖ ^ 2`. -/
theorem norm_zetaRatio_two_sq (ζ : ℂ) (α : ℝ) :
    ‖zetaRatio ζ α 2‖ ^ 2 = zetaClunieWeight ζ α 1 / ‖QAnalogue.qInt ζ 2 - 1‖ ^ 2 := by
  rw [zetaRatio_apply, show (2 - 1 : ℕ) = 1 from rfl, QAnalogue.qInt_one_right, norm_div, div_pow,
    zetaClunieWeight_one]
  congr 1
  have hnum : ((1 - 2 * α : ℝ) : ℂ) + 1 = ((2 * (1 - α) : ℝ) : ℂ) := by push_cast; ring
  rw [hnum, norm_real, Real.norm_eq_abs, sq_abs]; ring

/-- **Non-vanishing of `[k]_ζ - 1`.** If `ζ ≠ 0`, `0 ≤ α`, `2 ≤ k`, and
`α < (QAnalogue.qInt ζ (k - 1)).re`, then `QAnalogue.qInt ζ k ≠ 1`. -/
theorem qInt_ne_one_of_re_gt {ζ : ℂ} (hζ0 : ζ ≠ 0) {α : ℝ} (hα : 0 ≤ α) {k : ℕ} (hk : 2 ≤ k)
    (hre : α < (QAnalogue.qInt ζ (k - 1)).re) : QAnalogue.qInt ζ k ≠ 1 := by
  have hq_ne : QAnalogue.qInt ζ (k - 1) ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hre; linarith
  intro h1
  have hsucc : QAnalogue.qInt ζ k = 1 + ζ * QAnalogue.qInt ζ (k - 1) := by
    conv_lhs => rw [show k = k - 1 + 1 by omega]
    exact QAnalogue.qInt_succ' ζ (k - 1)
  exact mul_ne_zero hζ0 hq_ne (by linear_combination h1 - hsucc)

end WeightsAndRatios

/-! ### 2. Clunie Coefficient Inequality on $S_\zeta^*(\alpha)$ and Degenerate Counterexamples -/

section ClunieZetaStarlike

/-- **Denominator-cleared Clunie inequality on $S_\zeta^*(\alpha)$.** For `‖ζ‖ ≤ 1`,
`hf : IsZetaStarlikeOfOrder ζ α f`, and `1 ≤ n`,
`‖[n]_ζ - 1‖ ^ 2 * ‖a_n‖ ^ 2 ≤ ∑ k ∈ Finset.Icc 1 (n - 1), zetaClunieWeight ζ α k * ‖a_k‖ ^ 2`. -/
theorem IsZetaStarlikeOfOrder.mul_norm_taylorCoeffZero_sq_le {ζ : ℂ}
    (hζ : ‖ζ‖ ≤ 1) {α : ℝ} {f : ℂ → ℂ} (hf : IsZetaStarlikeOfOrder ζ α f) {n : ℕ} (hn : 1 ≤ n) :
    ‖QAnalogue.qInt ζ n - 1‖ ^ 2 * ‖taylorCoeffZero f n‖ ^ 2 ≤
      ∑ k ∈ Finset.Icc 1 (n - 1), zetaClunieWeight ζ α k * ‖taylorCoeffZero f k‖ ^ 2 := by
  have hA := hf.isNormalizedAnalytic
  let u : ℂ → ℂ := fun z ↦ z * zetaDeriv ζ f z - f z
  let v : ℂ → ℂ := fun z ↦ z * zetaDeriv ζ f z + ((1 - 2 * α : ℝ) : ℂ) * f z
  have hzd_diff : DifferentiableOn ℂ (fun z ↦ z * zetaDeriv ζ f z) (Metric.ball 0 1) :=
    differentiableOn_id.mul (differentiableOn_zetaDeriv hζ hA.differentiableOn)
  have hu_diff : DifferentiableOn ℂ u (Metric.ball 0 1) := hzd_diff.sub hA.differentiableOn
  have hv_diff : DifferentiableOn ℂ v (Metric.ball 0 1) :=
    hzd_diff.add (hA.differentiableOn.const_mul _)
  have hv0 : v 0 = 0 := by simp [v, hA.map_zero]
  have hclunie := norm_taylorCoeffZero_sq_le_sum_Icc_sub_of_eqOn_schwarz_mul
    hu_diff hv_diff hv0 (hf.isSchwarzMap_zetaSchwarzMap hζ)
    (fun _ hz ↦ hf.mul_zetaDeriv_sub_eq_zetaSchwarzMap_mul hζ hz) hn
  have hu_coeff : ∀ k : ℕ,
      taylorCoeffZero u k = (QAnalogue.qInt ζ k - 1) * taylorCoeffZero f k := fun k ↦
    taylorCoeffZero_eq_of_hasSum_on_ball
      (fun _ hz ↦ hasSum_mul_zetaDeriv_sub hζ hA.differentiableOn hz) k
  have hv_coeff : ∀ k : ℕ,
      taylorCoeffZero v k = (((1 - 2 * α : ℝ) : ℂ) + QAnalogue.qInt ζ k) * taylorCoeffZero f k :=
    fun k ↦ by
      rw [taylorCoeffZero_eq_of_hasSum_on_ball
        (fun _ hz ↦ hasSum_mul_zetaDeriv_add hζ α hA.differentiableOn hz) k, add_comm]
  rw [hu_coeff n, norm_mul, mul_pow] at hclunie
  refine hclunie.trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [hv_coeff k, hu_coeff k, norm_mul, norm_mul, mul_pow, mul_pow, zetaClunieWeight_apply]; ring

/-- **Divided Clunie inequality on $S_\zeta^*(\alpha)$.** For `‖ζ‖ ≤ 1`,
`hf : IsZetaStarlikeOfOrder ζ α f`, `1 ≤ n`, and `QAnalogue.qInt ζ n ≠ 1`,
`‖a_n‖ ^ 2 ≤ (∑ k ∈ Finset.Icc 1 (n - 1), zetaClunieWeight ζ α k * ‖a_k‖ ^ 2) / ‖[n]_ζ - 1‖ ^ 2`.
-/
theorem IsZetaStarlikeOfOrder.norm_taylorCoeffZero_sq_le_div {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {α : ℝ}
    {f : ℂ → ℂ} (hf : IsZetaStarlikeOfOrder ζ α f) {n : ℕ} (hn : 1 ≤ n)
    (hqn : QAnalogue.qInt ζ n ≠ 1) :
    ‖taylorCoeffZero f n‖ ^ 2 ≤
      (∑ k ∈ Finset.Icc 1 (n - 1), zetaClunieWeight ζ α k * ‖taylorCoeffZero f k‖ ^ 2) /
        ‖QAnalogue.qInt ζ n - 1‖ ^ 2 := by
  have hden : 0 < ‖QAnalogue.qInt ζ n - 1‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hqn))
  rw [le_div_iff₀ hden, mul_comm]
  exact hf.mul_norm_taylorCoeffZero_sq_le hζ hn

private lemma isNormalizedAnalytic_mul_exp_pow {m : ℕ} (hm : 1 ≤ m) (c : ℂ) :
    IsNormalizedAnalytic (fun z : ℂ ↦ z * Complex.exp (c * z ^ m)) := by
  have hf_diff : DifferentiableOn ℂ (fun z : ℂ ↦ z * Complex.exp (c * z ^ m)) (Metric.ball 0 1) :=
    (differentiable_id.mul
      (((differentiable_const c).mul (differentiable_pow m)).cexp)).differentiableOn
  have hexp_d : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp (c * z ^ m)) 0 :=
    ((differentiableAt_const c).mul (differentiableAt_id.pow m)).cexp
  have hf_d0 : HasDerivAt (fun z : ℂ ↦ z * Complex.exp (c * z ^ m)) 1 0 :=
    ((hasDerivAt_id' (0 : ℂ)).fun_mul hexp_d.hasDerivAt).congr_deriv <| by
      rw [zero_pow (by omega : m ≠ 0), mul_zero, exp_zero, one_mul, zero_mul, add_zero]
  exact isNormalizedAnalytic_iff.mpr ⟨hf_diff, by simp, hf_d0.deriv⟩

private lemma dslope_mul_exp_pow {m : ℕ} (hm : 1 ≤ m) (c z : ℂ) :
    dslope (fun w : ℂ ↦ w * Complex.exp (c * w ^ m)) 0 z = Complex.exp (c * z ^ m) := by
  have hA := isNormalizedAnalytic_mul_exp_pow hm c
  by_cases hz0 : z = 0
  · subst hz0; rw [hA.dslope_zero, zero_pow (by omega : m ≠ 0), mul_zero, exp_zero]
  · rw [hA.dslope_eq_div hz0, mul_div_cancel_left₀ _ hz0]

private lemma taylorCoeffZero_mul_exp_pow {m : ℕ} (hm : 1 ≤ m) (c : ℂ) :
    taylorCoeffZero (fun z : ℂ ↦ z * Complex.exp (c * z ^ m)) (m + 1) = c := by
  let a : ℕ → ℂ := fun j ↦
    if j = 0 then 0
    else if m ∣ (j - 1) then c ^ ((j - 1) / m) / (((j - 1) / m).factorial : ℂ)
    else 0
  have hg_inj : Function.Injective (fun k : ℕ ↦ k * m + 1) := fun _ _ h ↦
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) (Nat.succ.inj h)
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun j : ℕ ↦ a j * z ^ j) (z * Complex.exp (c * z ^ m)) := fun z _ ↦ by
    have hexp : HasSum (fun k : ℕ ↦ (c * z ^ m) ^ k / (k.factorial : ℂ))
        (Complex.exp (c * z ^ m)) := by
      rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp (c * z ^ m)
    refine (hg_inj.hasSum_iff fun j hj ↦ ?_).mp ((hexp.mul_left z).congr_fun fun k ↦ ?_)
    · have ha0 : a j = 0 := by
        dsimp only [a]; split_ifs with h0 hdvd
        · rfl
        · exfalso; obtain ⟨k, hk⟩ := hdvd; exact hj ⟨k, by dsimp only; rw [mul_comm]; omega⟩
        · rfl
      rw [ha0, zero_mul]
    · dsimp only [Function.comp_apply, a]
      rw [ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero _ h).elim), Nat.add_sub_cancel,
        ite_eq_left_iff.mpr (fun h ↦ (h (dvd_mul_left m k)).elim),
        Nat.mul_div_cancel k (by omega : 0 < m), mul_pow, ← pow_mul, mul_comm m k, pow_succ]
      ring
  rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum (m + 1)]
  dsimp only [a]
  rw [ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero _ h).elim), Nat.add_sub_cancel,
    ite_eq_left_iff.mpr (fun h ↦ (h (dvd_refl m)).elim), Nat.div_self (by omega : 0 < m)]
  simp

/-- At `ζ = 0`, every positive $q$-integer equals `1`. -/
theorem qInt_zero_eq_one {n : ℕ} (hn : 1 ≤ n) : QAnalogue.qInt (0 : ℂ) n = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [QAnalogue.qInt_succ', zero_mul, add_zero]

/-- For every `α < 1` and every `c : ℂ`, `z ↦ z * Complex.exp (c * z)` belongs to
`IsZetaStarlikeOfOrder 0 α`. -/
theorem isZetaStarlikeOfOrder_zero_mul_exp {α : ℝ} (hα : α < 1) (c : ℂ) :
    IsZetaStarlikeOfOrder 0 α (fun z ↦ z * Complex.exp (c * z)) := by
  have hA : IsNormalizedAnalytic (fun z : ℂ ↦ z * Complex.exp (c * z)) := by
    simpa only [pow_one] using isNormalizedAnalytic_mul_exp_pow (m := 1) le_rfl c
  have h0_norm : ‖(0 : ℂ)‖ ≤ 1 := by simp
  refine isZetaStarlikeOfOrder_iff.mpr ⟨hA, fun z _ ↦ ?_, fun z hz ↦ ?_⟩
  · have hd := dslope_mul_exp_pow (m := 1) le_rfl c z
    simp only [pow_one] at hd
    rw [hd]
    exact Complex.exp_ne_zero _
  · have hlog : zetaLogDerivNormalized 0 (fun w ↦ w * Complex.exp (c * w)) z = 1 := by
      by_cases hz0 : z = 0
      · subst hz0; exact zetaLogDerivNormalized_zero h0_norm hA
      · rw [zetaLogDerivNormalized_eq_mul_qDeriv_div h0_norm zero_ne_one hA.differentiableOn
          hA.map_zero hz hz0, QCalculus.qDeriv_of_ne_zero hz0]
        simp only [zero_mul, sub_zero, one_mul]
        have hfne : z * Complex.exp (c * z) ≠ 0 := mul_ne_zero hz0 (Complex.exp_ne_zero _)
        field_simp [hz0, hfne]
    rw [hlog, one_re]; exact hα

/-- Second Taylor coefficient at `0` of `z ↦ z * Complex.exp (c * z)` equals `c`. -/
theorem taylorCoeffZero_mul_exp_two (c : ℂ) :
    taylorCoeffZero (fun z ↦ z * Complex.exp (c * z)) 2 = c := by
  simpa only [pow_one] using taylorCoeffZero_mul_exp_pow (m := 1) le_rfl c

/-- **Counterexample at `ζ = 0` (`[n]_0 = 1`).** For every `α ∈ Set.Ico 0 1` and every `M > 0`,
there exists `f ∈ IsZetaStarlikeOfOrder 0 α` with `‖taylorCoeffZero f 2‖ = M` while
`∀ k ≥ 1, α < ([k]_0).re` and `[2]_0 = 1`, showing that both the `[n]_ζ ≠ 1` guard in the divided
Clunie inequality and the `ζ ≠ 0` guard in the inductive product bounds are indispensable. -/
theorem counterexample_clunie_div_zero {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) {M : ℝ} (hM : 0 < M) :
    ∃ f : ℂ → ℂ, IsZetaStarlikeOfOrder 0 α f ∧
      (∀ k : ℕ, 1 ≤ k → α < (QAnalogue.qInt (0 : ℂ) k).re) ∧
      QAnalogue.qInt (0 : ℂ) 2 = 1 ∧ ‖taylorCoeffZero f 2‖ = M ∧
      (∑ k ∈ Finset.Icc 1 1, zetaClunieWeight 0 α k * ‖taylorCoeffZero f k‖ ^ 2) /
        ‖QAnalogue.qInt (0 : ℂ) 2 - 1‖ ^ 2 < ‖taylorCoeffZero f 2‖ ^ 2 := by
  refine ⟨fun z ↦ z * Complex.exp ((M : ℂ) * z), isZetaStarlikeOfOrder_zero_mul_exp hα.2 (M : ℂ),
    fun k hk ↦ by rw [qInt_zero_eq_one hk, one_re]; exact hα.2,
    qInt_zero_eq_one (by omega), ?_, ?_⟩
  · rw [taylorCoeffZero_mul_exp_two, norm_real, Real.norm_of_nonneg hM.le]
  · rw [qInt_zero_eq_one (by omega), sub_self, norm_zero, zero_pow two_ne_zero, div_zero,
      taylorCoeffZero_mul_exp_two, norm_real, Real.norm_of_nonneg hM.le]
    exact sq_pos_of_pos hM

/-- At `ζ = -1`, the third $q$-integer equals `1`. -/
theorem qInt_neg_one_three : QAnalogue.qInt (-1 : ℂ) 3 = 1 := by
  rw [QAnalogue.qInt_succ, QAnalogue.qInt_succ, QAnalogue.qInt_one_right]; ring

/-- For every `α < 1` and every `c : ℂ`, the odd analytic function `z ↦ z * Complex.exp (c * z ^ 2)`
belongs to `IsZetaStarlikeOfOrder (-1) α`. -/
theorem isZetaStarlikeOfOrder_neg_one_mul_exp_sq {α : ℝ} (hα : α < 1) (c : ℂ) :
    IsZetaStarlikeOfOrder (-1) α (fun z ↦ z * Complex.exp (c * z ^ 2)) := by
  have hA := isNormalizedAnalytic_mul_exp_pow (m := 2) (by omega) c
  have h1_norm : ‖(-1 : ℂ)‖ ≤ 1 := by simp
  have h1_ne : (-1 : ℂ) ≠ 1 := by norm_num
  refine isZetaStarlikeOfOrder_iff.mpr ⟨hA, fun z _ ↦ ?_, fun z hz ↦ ?_⟩
  · rw [dslope_mul_exp_pow (m := 2) (by omega) c z]; exact Complex.exp_ne_zero _
  · have hlog : zetaLogDerivNormalized (-1) (fun w ↦ w * Complex.exp (c * w ^ 2)) z = 1 := by
      by_cases hz0 : z = 0
      · subst hz0; exact zetaLogDerivNormalized_zero h1_norm hA
      · rw [zetaLogDerivNormalized_eq_mul_qDeriv_div h1_norm h1_ne hA.differentiableOn
          hA.map_zero hz hz0, QCalculus.qDeriv_of_ne_zero hz0]
        have hodd : (-1 : ℂ) * z * Complex.exp (c * ((-1 : ℂ) * z) ^ 2) =
            -(z * Complex.exp (c * z ^ 2)) := by
          rw [show ((-1 : ℂ) * z) ^ 2 = z ^ 2 by ring]; ring
        rw [hodd, sub_neg_eq_add]
        have hfne : z * Complex.exp (c * z ^ 2) ≠ 0 := mul_ne_zero hz0 (Complex.exp_ne_zero _)
        have h2 : (1 : ℂ) - (-1 : ℂ) ≠ 0 := by norm_num
        field_simp [hz0, hfne, h2]; ring
    rw [hlog, one_re]; exact hα

/-- Third Taylor coefficient at `0` of `z ↦ z * Complex.exp (c * z ^ 2)` equals `c`. -/
theorem taylorCoeffZero_mul_exp_sq_three (c : ℂ) :
    taylorCoeffZero (fun z ↦ z * Complex.exp (c * z ^ 2)) 3 = c :=
  taylorCoeffZero_mul_exp_pow (m := 2) (by omega) c

/-- **Nonzero-parameter counterexample at `ζ = -1` (`[3]_{-1} = 1`).** For every
`α ∈ Set.Ico 0 1` and every `M > 0`, there exists `f ∈ IsZetaStarlikeOfOrder (-1) α` with
`‖taylorCoeffZero f 3‖ = M` while `[3]_{-1} = 1`, showing that the `[n]_ζ ≠ 1` non-vanishing
hypothesis is indispensable even when `ζ ≠ 0`. -/
theorem counterexample_clunie_div_neg_one {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) {M : ℝ}
    (hM : 0 < M) :
    ∃ f : ℂ → ℂ, IsZetaStarlikeOfOrder (-1) α f ∧ QAnalogue.qInt (-1 : ℂ) 3 = 1 ∧
      ‖taylorCoeffZero f 3‖ = M ∧
      (∑ k ∈ Finset.Icc 1 2, zetaClunieWeight (-1) α k * ‖taylorCoeffZero f k‖ ^ 2) /
        ‖QAnalogue.qInt (-1 : ℂ) 3 - 1‖ ^ 2 < ‖taylorCoeffZero f 3‖ ^ 2 := by
  refine ⟨fun z ↦ z * Complex.exp ((M : ℂ) * z ^ 2),
    isZetaStarlikeOfOrder_neg_one_mul_exp_sq hα.2 (M : ℂ), qInt_neg_one_three, ?_, ?_⟩
  · rw [taylorCoeffZero_mul_exp_sq_three, norm_real, Real.norm_of_nonneg hM.le]
  · rw [qInt_neg_one_three, sub_self, norm_zero, zero_pow two_ne_zero, div_zero,
      taylorCoeffZero_mul_exp_sq_three, norm_real, Real.norm_of_nonneg hM.le]
    exact sq_pos_of_pos hM

end ClunieZetaStarlike

/-! ### 3. Inductive Sum and Product Bounds on $S_\zeta^*(\alpha)$ -/

section InductiveBounds

private lemma sum_zetaClunieWeight_step {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {α : ℝ} {f : ℂ → ℂ}
    (hf : IsZetaStarlikeOfOrder ζ α f) {K : ℕ} (hK : 2 ≤ K) (hPK : 0 ≤ zetaClunieWeight ζ α K)
    (hK_ne : QAnalogue.qInt ζ K ≠ 1) (hK1_ne : QAnalogue.qInt ζ (K + 1) ≠ 1) :
    (∑ k ∈ Finset.Icc 1 K, zetaClunieWeight ζ α k * ‖taylorCoeffZero f k‖ ^ 2) /
        ‖QAnalogue.qInt ζ (K + 1) - 1‖ ^ 2 ≤
      ‖zetaRatio ζ α (K + 1)‖ ^ 2 *
        ((∑ k ∈ Finset.Icc 1 (K - 1), zetaClunieWeight ζ α k * ‖taylorCoeffZero f k‖ ^ 2) /
          ‖QAnalogue.qInt ζ K - 1‖ ^ 2) := by
  set S : ℝ := ∑ k ∈ Finset.Icc 1 (K - 1), zetaClunieWeight ζ α k * ‖taylorCoeffZero f k‖ ^ 2
  set dK : ℝ := ‖QAnalogue.qInt ζ K - 1‖ ^ 2
  set dK1 : ℝ := ‖QAnalogue.qInt ζ (K + 1) - 1‖ ^ 2
  have hdK : 0 < dK := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hK_ne))
  have hdK1 : 0 < dK1 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hK1_ne))
  have hsplit : ∑ k ∈ Finset.Icc 1 K, zetaClunieWeight ζ α k * ‖taylorCoeffZero f k‖ ^ 2 =
      S + zetaClunieWeight ζ α K * ‖taylorCoeffZero f K‖ ^ 2 := by
    have hset : Finset.Icc 1 K = insert K (Finset.Icc 1 (K - 1)) := by
      conv_lhs => rw [show K = K - 1 + 1 by omega]
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ K)] using icc_succ_eq_insert (a := 1) (b := K - 1)
        (by omega)
    rw [hset, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
  have hclunie : ‖taylorCoeffZero f K‖ ^ 2 ≤ S / dK :=
    hf.norm_taylorCoeffZero_sq_le_div hζ (by omega) hK_ne
  have hle : (S + zetaClunieWeight ζ α K * ‖taylorCoeffZero f K‖ ^ 2) / dK1 ≤
      (S + zetaClunieWeight ζ α K * (S / dK)) / dK1 :=
    div_le_div_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hclunie hPK)) hdK1.le
  rw [hsplit]
  refine hle.trans_eq ?_
  rw [zetaRatio_apply, Nat.add_sub_cancel, norm_div, div_pow, ← zetaClunieWeight_add_norm_sq ζ α K]
  change (S + zetaClunieWeight ζ α K * (S / dK)) / dK1 =
    (dK + zetaClunieWeight ζ α K) / dK1 * (S / dK)
  field_simp [hdK.ne', hdK1.ne']

/-- **Inductive Clunie sum bound on $S_\zeta^*(\alpha)$.** For `‖ζ‖ ≤ 1`, `ζ ≠ 0`,
`α ∈ Set.Ico 0 1`, `hf : IsZetaStarlikeOfOrder ζ α f`, `2 ≤ n`, and
`∀ k ∈ Finset.Icc 1 (n - 1), α < (QAnalogue.qInt ζ k).re`,
`(∑_{k=1}^{n-1} P(k) ‖a_k‖^2) / ‖[n]_ζ - 1‖^2 ≤ ∏_{k=2}^n ‖Q(k)‖^2`. -/
theorem IsZetaStarlikeOfOrder.sum_zetaClunieWeight_div_le_prod {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1)
    (hζ0 : ζ ≠ 0) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) {f : ℂ → ℂ}
    (hf : IsZetaStarlikeOfOrder ζ α f) {n : ℕ} (hn : 2 ≤ n)
    (hre : ∀ k ∈ Finset.Icc 1 (n - 1), α < (QAnalogue.qInt ζ k).re) :
    (∑ k ∈ Finset.Icc 1 (n - 1), zetaClunieWeight ζ α k * ‖taylorCoeffZero f k‖ ^ 2) /
        ‖QAnalogue.qInt ζ n - 1‖ ^ 2 ≤
      ∏ k ∈ Finset.Icc 2 n, ‖zetaRatio ζ α k‖ ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [show (2 - 1 : ℕ) = 1 from rfl, Finset.Icc_self, Finset.sum_singleton,
      Finset.prod_singleton, taylorCoeffZero_one, hf.isNormalizedAnalytic.deriv_zero, norm_one,
      one_pow, mul_one, norm_zetaRatio_two_sq, le_refl]
  | succ K hK ih =>
    have hre_prev : ∀ k ∈ Finset.Icc 1 (K - 1), α < (QAnalogue.qInt ζ k).re := fun k hk ↦
      hre k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
        have := (Finset.mem_Icc.mp hk).2; omega⟩)
    have hre_K : α < (QAnalogue.qInt ζ K).re := hre K (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hK_ne : QAnalogue.qInt ζ K ≠ 1 :=
      qInt_ne_one_of_re_gt hζ0 hα.1 hK (hre (K - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    have hK1_ne : QAnalogue.qInt ζ (K + 1) ≠ 1 :=
      qInt_ne_one_of_re_gt hζ0 hα.1 (by omega) (by simpa only [Nat.add_sub_cancel] using hre_K)
    have hstep := sum_zetaClunieWeight_step hζ hf hK (zetaClunieWeight_pos hα.2 hre_K).le
      hK_ne hK1_ne
    rw [Nat.add_sub_cancel, icc_succ_eq_insert (by omega),
      Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
    exact hstep.trans (mul_le_mul_of_nonneg_left (ih hre_prev) (sq_nonneg _))

/-- **Complex product coefficient bound on $S_\zeta^*(\alpha)$.** For `‖ζ‖ ≤ 1`, `ζ ≠ 0`,
`α ∈ Set.Ico 0 1`, `hf : IsZetaStarlikeOfOrder ζ α f`, `1 ≤ n`, and
`∀ k ∈ Finset.Icc 1 (n - 1), α < (QAnalogue.qInt ζ k).re`,
`‖a_n‖ ≤ ∏_{k=2}^n ‖((1 - 2α) + [k - 1]_ζ) / ([k]_ζ - 1)‖`. -/
theorem IsZetaStarlikeOfOrder.norm_taylorCoeffZero_le_prod {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) (hζ0 : ζ ≠ 0)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) {f : ℂ → ℂ} (hf : IsZetaStarlikeOfOrder ζ α f) {n : ℕ}
    (hn : 1 ≤ n) (hre : ∀ k ∈ Finset.Icc 1 (n - 1), α < (QAnalogue.qInt ζ k).re) :
    ‖taylorCoeffZero f n‖ ≤
      ∏ k ∈ Finset.Icc 2 n,
        ‖(((1 - 2 * α : ℝ) : ℂ) + QAnalogue.qInt ζ (k - 1)) / (QAnalogue.qInt ζ k - 1)‖ := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp [taylorCoeffZero_one, hf.isNormalizedAnalytic.deriv_zero]
  · have hqn : QAnalogue.qInt ζ n ≠ 1 :=
      qInt_ne_one_of_re_gt hζ0 hα.1 hn2
        (hre (n - 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
    have hsq : ‖taylorCoeffZero f n‖ ^ 2 ≤ (∏ k ∈ Finset.Icc 2 n, ‖zetaRatio ζ α k‖) ^ 2 := by
      rw [← Finset.prod_pow]
      exact (hf.norm_taylorCoeffZero_sq_le_div hζ hn hqn).trans
        (hf.sum_zetaClunieWeight_div_le_prod hζ hζ0 hα hn2 hre)
    have hnn : 0 ≤ ∏ k ∈ Finset.Icc 2 n, ‖zetaRatio ζ α k‖ :=
      Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    simpa only [zetaRatio_apply] using (abs_le_of_sq_le_sq' hsq hnn).2

/-- For the genuinely non-real complex parameter `ζ = (1 / 4 : ℂ) * I`, every positive $q$-integer
satisfies `(1 / 4 : ℝ) < (QAnalogue.qInt ζ k).re`. -/
theorem re_qInt_quarter_I_gt_quarter {k : ℕ} (hk : 1 ≤ k) :
    (1 / 4 : ℝ) < (QAnalogue.qInt ((1 / 4 : ℂ) * Complex.I) k).re := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  set ζ : ℂ := (1 / 4 : ℂ) * Complex.I
  have hζ_norm : ‖ζ‖ = 1 / 4 := by simp [ζ]
  have hsum_le : ∑ i ∈ Finset.range m, (1 / 4 : ℝ) ^ i ≤ 4 / 3 := by
    have hmul : (1 - (1 / 4 : ℝ)) * ∑ i ∈ Finset.range m, (1 / 4 : ℝ) ^ i =
        1 - (1 / 4 : ℝ) ^ m := by
      simpa only [QAnalogue.qInt_def] using QAnalogue.one_sub_mul_qInt (1 / 4 : ℝ) m
    have hpow_nn : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ m := by positivity
    linarith
  have hq_norm : ‖QAnalogue.qInt ζ m‖ ≤ 4 / 3 := by
    rw [QAnalogue.qInt_def]
    exact (norm_sum_le _ _).trans (by simpa only [norm_pow, hζ_norm] using hsum_le)
  have habs : |(ζ * QAnalogue.qInt ζ m).re| ≤ 1 / 3 :=
    (Complex.abs_re_le_norm _).trans (by rw [norm_mul, hζ_norm]; linarith)
  rw [QAnalogue.qInt_succ', add_re, one_re]
  linarith [(abs_le.mp habs).1]

/-- For the genuinely non-real complex parameter `ζ = (1 / 4 : ℂ) * I` and `α = 1 / 4`, the
non-identity polynomial `z ↦ z + (1 / 10 : ℂ) * z ^ 2` belongs to `IsZetaStarlikeOfOrder ζ α`. -/
theorem isZetaStarlikeOfOrder_quarter_I_quadratic :
    IsZetaStarlikeOfOrder ((1 / 4 : ℂ) * Complex.I) (1 / 4)
      (fun z ↦ z + (1 / 10 : ℂ) * z ^ 2) := by
  set ζ : ℂ := (1 / 4 : ℂ) * Complex.I
  let f : ℂ → ℂ := fun z ↦ z + (1 / 10 : ℂ) * z ^ 2
  have hζ_norm : ‖ζ‖ = 1 / 4 := by simp [ζ]
  have hζ_le : ‖ζ‖ ≤ 1 := by linarith
  have hζ_ne1 : ζ ≠ 1 := fun h ↦ by have := congrArg Complex.im h; simp [ζ] at this
  have hA : IsNormalizedAnalytic f := isNormalizedAnalytic_iff.mpr
    ⟨(differentiable_id.add ((differentiable_const _).mul (differentiable_pow 2))).differentiableOn,
      by simp [f], (((hasDerivAt_id' (0 : ℂ)).add
        ((hasDerivAt_pow 2 (0 : ℂ)).const_mul (1 / 10 : ℂ))).congr_deriv (by norm_num)).deriv⟩
  have hd_eq : ∀ z : ℂ, dslope f 0 z = 1 + (1 / 10 : ℂ) * z := fun z ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [hA.dslope_zero]; ring
    · rw [hA.dslope_eq_div hz0]; dsimp only [f]; field_simp [hz0]
  have hd_lb : ∀ z ∈ Metric.ball (0 : ℂ) 1, (9 / 10 : ℝ) < ‖1 + (1 / 10 : ℂ) * z‖ := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hnorm10 : ‖(1 / 10 : ℂ) * z‖ < 1 / 10 := by
      rw [norm_mul, show ‖(1 / 10 : ℂ)‖ = 1 / 10 by norm_num]; linarith
    have htri := norm_sub_norm_le (1 : ℂ) (-((1 / 10 : ℂ) * z))
    rw [sub_neg_eq_add, norm_one, norm_neg] at htri
    linarith
  have hd_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := fun z hz ↦ by
    rw [hd_eq z]; exact norm_pos_iff.mp (by linarith [hd_lb z hz])
  refine isZetaStarlikeOfOrder_iff.mpr ⟨hA, hd_ne, fun z hz ↦ ?_⟩
  have hzd : zetaDeriv ζ f z = 1 + (1 / 10 : ℂ) * (1 + ζ) * z := by
    by_cases hz0 : z = 0
    · subst hz0; rw [zetaDeriv_zero hζ_le hA.differentiableOn, hA.deriv_zero]; ring
    · rw [zetaDeriv_eq_qDeriv hζ_le hζ_ne1 hA.differentiableOn hz,
        QCalculus.qDeriv_of_ne_zero hz0]
      dsimp only [f]
      field_simp [sub_ne_zero.mpr (Ne.symm hζ_ne1), hz0]; ring
  have hdiff : zetaLogDerivNormalized ζ f z - 1 =
      ((1 / 10 : ℂ) * ζ * z) / (1 + (1 / 10 : ℂ) * z) := by
    have hden_ne : 1 + (1 / 10 : ℂ) * z ≠ 0 := hd_eq z ▸ hd_ne z hz
    rw [zetaLogDerivNormalized_def, hzd, hd_eq z, div_sub_one hden_ne]
    ring
  have hnum_lt : ‖(1 / 10 : ℂ) * ζ * z‖ < 1 / 40 := by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rw [norm_mul, norm_mul, show ‖(1 / 10 : ℂ)‖ = 1 / 10 by norm_num, hζ_norm]; linarith
  have hquot_lt : ‖zetaLogDerivNormalized ζ f z - 1‖ < 1 / 36 := by
    rw [hdiff, norm_div, div_lt_iff₀ (by linarith [hd_lb z hz])]
    linarith [hd_lb z hz]
  have hle := (abs_le.mp (Complex.abs_re_le_norm (zetaLogDerivNormalized ζ f z - 1))).1
  rw [sub_re, one_re] at hle
  linarith

/-- **Intended-domain non-vacuity witness for the complex product bound.** There exist a genuinely
non-real parameter `ζ` (`‖ζ‖ ≤ 1`, `ζ ≠ 0`, `ζ.im ≠ 0`), order `α ∈ Set.Ico 0 1`, and non-identity
function `f ∈ IsZetaStarlikeOfOrder ζ α` satisfying `α < (QAnalogue.qInt ζ k).re` for every
`1 ≤ k`. -/
theorem exists_nonreal_isZetaStarlikeOfOrder_nonid :
    ∃ (ζ : ℂ) (α : ℝ) (f : ℂ → ℂ), ‖ζ‖ ≤ 1 ∧ ζ ≠ 0 ∧ ζ.im ≠ 0 ∧ α ∈ Set.Ico (0 : ℝ) 1 ∧
      IsZetaStarlikeOfOrder ζ α f ∧ f ≠ id ∧
      ∀ k : ℕ, 1 ≤ k → α < (QAnalogue.qInt ζ k).re := by
  refine ⟨(1 / 4 : ℂ) * Complex.I, 1 / 4, fun z ↦ z + (1 / 10 : ℂ) * z ^ 2, ?_, ?_, ?_, ?_,
    isZetaStarlikeOfOrder_quarter_I_quadratic, ?_, fun _ hk ↦ re_qInt_quarter_I_gt_quarter hk⟩
  · simp; norm_num
  · simp
  · simp
  · constructor <;> norm_num
  · intro h; have hval := congrFun h 1; norm_num at hval

end InductiveBounds

/-! ### 4. $q$-Starlike Specialization, Strict Non-Attainment, and Classical $q \to 1^-$ Limit -/

section QStarlikeBounds

private lemma norm_ofReal_le_one_of_Ioo {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ‖(q : ℂ)‖ ≤ 1 := by
  rw [norm_real, Real.norm_of_nonneg hq.1.le]; exact hq.2.le

private lemma qInt_sub_one_pos {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 2 ≤ k) :
    0 < QAnalogue.qInt q k - 1 := by
  have hsucc : QAnalogue.qInt q k = 1 + q * QAnalogue.qInt q (k - 1) := by
    conv_lhs => rw [show k = k - 1 + 1 by omega]
    exact QAnalogue.qInt_succ' q (k - 1)
  rw [hsucc, add_sub_cancel_left]
  exact mul_pos hq.1 (QCalculus.qInt_pos hq.1.le (by omega))

private lemma ofReal_qInt (q : ℝ) (k : ℕ) :
    ((QAnalogue.qInt q k : ℝ) : ℂ) = QAnalogue.qInt (q : ℂ) k :=
  QAnalogue.map_qInt Complex.ofRealHom q k

private lemma norm_zetaRatio_zero_ofReal {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 2 ≤ k) :
    ‖zetaRatio (q : ℂ) 0 k‖ = (1 + QAnalogue.qInt q (k - 1)) / (QAnalogue.qInt q k - 1) := by
  have hnum_pos : 0 < 1 + QAnalogue.qInt q (k - 1) := by
    linarith [QCalculus.qInt_pos hq.1.le (by omega : 0 < k - 1)]
  have hcast : zetaRatio (q : ℂ) 0 k =
      (((1 + QAnalogue.qInt q (k - 1)) / (QAnalogue.qInt q k - 1) : ℝ) : ℂ) := by
    rw [zetaRatio_apply, ← ofReal_qInt q (k - 1), ← ofReal_qInt q k]
    push_cast; simp
  rw [hcast, norm_real, Real.norm_of_nonneg (div_pos hnum_pos (qInt_sub_one_pos hq hk)).le]

/-- **First-order coefficient relation on $S_q^*$.** For `q ∈ Set.Ioo 0 1` and
`hf : IsQStarlike q f`, `(q : ℂ) * taylorCoeffZero f 2 = 2 * deriv (zetaSchwarzMap (q : ℂ) 0 f) 0`.
-/
theorem IsQStarlike.mul_taylorCoeffZero_two_eq {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {f : ℂ → ℂ}
    (hf : IsQStarlike q f) :
    (q : ℂ) * taylorCoeffZero f 2 = 2 * deriv (zetaSchwarzMap (q : ℂ) 0 f) 0 := by
  have hq_norm := norm_ofReal_le_one_of_Ioo hq
  have hA := hf.isNormalizedAnalytic
  set ω := zetaSchwarzMap (q : ℂ) 0 f
  have hω : IsSchwarzMap ω := hf.isZetaStarlikeOfOrder.isSchwarzMap_zetaSchwarzMap hq_norm
  let u : ℂ → ℂ := fun z ↦ z * zetaDeriv (q : ℂ) f z - f z
  let v : ℂ → ℂ := fun z ↦ z * zetaDeriv (q : ℂ) f z + ((1 - 2 * (0 : ℝ) : ℝ) : ℂ) * f z
  let h : ℂ → ℂ := fun z ↦ dslope ω 0 z * dslope v 0 z
  have hv_diff : DifferentiableOn ℂ v (Metric.ball 0 1) :=
    (differentiableOn_id.mul (differentiableOn_zetaDeriv hq_norm hA.differentiableOn)).add
      (hA.differentiableOn.const_mul _)
  have hv0 : v 0 = 0 := by simp [v, hA.map_zero]
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    ((differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr
      hω.differentiableOn).mul
      ((differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hv_diff)
  have hu_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, u z = z ^ 2 * h z := fun z hz ↦ by
    have hω_mul : ω z = z * dslope ω 0 z := by
      have hs := sub_smul_dslope ω 0 z
      rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero] at hs; exact hs.symm
    have hv_mul : v z = z * dslope v 0 z := by
      have hs := sub_smul_dslope v 0 z
      rw [sub_zero, smul_eq_mul, hv0, sub_zero] at hs; exact hs.symm
    have hfunc := hf.isZetaStarlikeOfOrder.mul_zetaDeriv_sub_eq_zetaSchwarzMap_mul hq_norm hz
    change u z = ω z * v z at hfunc
    rw [hfunc, hω_mul, hv_mul]; dsimp only [h]; ring
  let seq : ℕ → ℂ := fun m ↦ if 2 ≤ m then taylorCoeffZero h (m - 2) else 0
  have hsum_u : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun m : ℕ ↦ seq m * z ^ m) (u z) :=
    fun z hz ↦ by
      have htail : HasSum (fun k : ℕ ↦ seq (k + 2) * z ^ (k + 2)) (u z) := by
        rw [hu_eq z hz]
        refine ((hasSum_taylorCoeffZero_mul_pow hh_diff hz).mul_left (z ^ 2)).congr_fun fun k ↦ ?_
        dsimp only [seq]
        rw [ite_eq_left_iff.mpr (fun hlt ↦ (hlt (Nat.le_add_left 2 k)).elim),
          Nat.add_sub_cancel, pow_add]; ring
      refine (hasSum_nat_add_iff' (f := fun m ↦ seq m * z ^ m) 2).mp ?_
      have hzero : ∑ i ∈ Finset.range 2, seq i * z ^ i = 0 := Finset.sum_eq_zero fun i hi ↦ by
        dsimp only [seq]
        have hlt : ¬ (2 ≤ i) := by have := Finset.mem_range.mp hi; omega
        rw [ite_eq_right_iff.mpr (fun hle ↦ (hlt hle).elim), zero_mul]
      rwa [hzero, sub_zero]
  have hu2_left : taylorCoeffZero u 2 = (q : ℂ) * taylorCoeffZero f 2 := by
    rw [taylorCoeffZero_eq_of_hasSum_on_ball
      (fun _ hz ↦ hasSum_mul_zetaDeriv_sub hq_norm hA.differentiableOn hz) 2,
      QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one, add_sub_cancel_left]
  have hv1 : deriv v 0 = 2 := by
    rw [← taylorCoeffZero_one, taylorCoeffZero_eq_of_hasSum_on_ball
      (fun _ hz ↦ hasSum_mul_zetaDeriv_add hq_norm 0 hA.differentiableOn hz) 1,
      QAnalogue.qInt_one_right, taylorCoeffZero_one, hA.deriv_zero]
    norm_num
  have hu2_right : taylorCoeffZero u 2 = 2 * deriv ω 0 := by
    rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum_u 2]
    simp only [seq, le_refl, ↓reduceIte, Nat.sub_self, taylorCoeffZero_zero, h, dslope_same, hv1]
    ring
  exact hu2_left.symm.trans hu2_right

/-- **Strict coefficient inequality (non-attainment) on $S_q^*$.** For every `q ∈ Set.Ioo 0 1`,
every `hf : IsQStarlike q f`, and every `2 ≤ n`, the $q$-starlike product bound holds with
strict inequality `<`, ruling out attainment on `Metric.ball (0 : ℂ) 1`. -/
theorem IsQStarlike.norm_taylorCoeffZero_lt_prod {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {f : ℂ → ℂ}
    (hf : IsQStarlike q f) {n : ℕ} (hn : 2 ≤ n) :
    ‖taylorCoeffZero f n‖ <
      ∏ k ∈ Finset.Icc 2 n, (1 + QAnalogue.qInt q (k - 1)) / (QAnalogue.qInt q k - 1) := by
  have hq_norm := norm_ofReal_le_one_of_Ioo hq
  have hq_ne : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq.1.ne'
  have hre_all : ∀ k : ℕ, 1 ≤ k → (0 : ℝ) < (QAnalogue.qInt (q : ℂ) k).re := fun k hk ↦ by
    rw [← ofReal_qInt q k, ofReal_re]; exact QCalculus.qInt_pos hq.1.le (by omega)
  have ha2_lt : ‖taylorCoeffZero f 2‖ < ‖zetaRatio (q : ℂ) 0 2‖ := by
    have hmul := congrArg norm (hf.mul_taylorCoeffZero_two_eq hq)
    rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hq.1.le,
      show ‖(2 : ℂ)‖ = 2 by norm_num] at hmul
    have hlt : q * ‖taylorCoeffZero f 2‖ < 2 := by
      linarith [hf.norm_deriv_zetaSchwarzMap_zero_lt_one hq]
    have hq2 : QAnalogue.qInt q 2 - 1 = q := by
      rw [QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one, add_sub_cancel_left]
    rw [norm_zetaRatio_zero_ofReal hq le_rfl, show (2 - 1 : ℕ) = 1 from rfl,
      QAnalogue.qInt_one_right, hq2, lt_div_iff₀ hq.1]
    linarith
  rcases eq_or_lt_of_le hn with rfl | hn3
  · simpa only [Finset.Icc_self, Finset.prod_singleton, norm_zetaRatio_zero_ofReal hq le_rfl] using
      ha2_lt
  · have hstrict_sum : ∀ m : ℕ, 3 ≤ m →
        (∑ k ∈ Finset.Icc 1 (m - 1), zetaClunieWeight (q : ℂ) 0 k * ‖taylorCoeffZero f k‖ ^ 2) /
            ‖QAnalogue.qInt (q : ℂ) m - 1‖ ^ 2 <
          ∏ k ∈ Finset.Icc 2 m, ‖zetaRatio (q : ℂ) 0 k‖ ^ 2 := fun m hm ↦ by
      induction m, hm using Nat.le_induction with
      | base =>
        have hP2_pos : 0 < zetaClunieWeight (q : ℂ) 0 2 :=
          zetaClunieWeight_pos zero_lt_one (hre_all 2 (by omega))
        have hd2 : 0 < ‖QAnalogue.qInt (q : ℂ) 2 - 1‖ ^ 2 :=
          sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr
            (qInt_ne_one_of_re_gt hq_ne le_rfl le_rfl (hre_all 1 le_rfl))))
        have hd3 : 0 < ‖QAnalogue.qInt (q : ℂ) 3 - 1‖ ^ 2 :=
          sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr
            (qInt_ne_one_of_re_gt hq_ne le_rfl (by omega) (hre_all 2 (by omega)))))
        have ha2_sq_lt : ‖taylorCoeffZero f 2‖ ^ 2 <
            zetaClunieWeight (q : ℂ) 0 1 / ‖QAnalogue.qInt (q : ℂ) 2 - 1‖ ^ 2 := by
          rw [← norm_zetaRatio_two_sq]
          exact pow_lt_pow_left₀ ha2_lt (norm_nonneg _) two_ne_zero
        have hsum2 : ∑ k ∈ Finset.Icc 1 2,
            zetaClunieWeight (q : ℂ) 0 k * ‖taylorCoeffZero f k‖ ^ 2 =
            zetaClunieWeight (q : ℂ) 0 1 +
              zetaClunieWeight (q : ℂ) 0 2 * ‖taylorCoeffZero f 2‖ ^ 2 := by
          rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
            taylorCoeffZero_one, hf.isNormalizedAnalytic.deriv_zero, norm_one, one_pow, mul_one]
        rw [show (3 - 1 : ℕ) = 2 from rfl, hsum2,
          show Finset.Icc 2 3 = {2, 3} by decide, Finset.prod_pair (by decide)]
        have hnum_lt : zetaClunieWeight (q : ℂ) 0 1 +
            zetaClunieWeight (q : ℂ) 0 2 * ‖taylorCoeffZero f 2‖ ^ 2 <
            zetaClunieWeight (q : ℂ) 0 1 + zetaClunieWeight (q : ℂ) 0 2 *
              (zetaClunieWeight (q : ℂ) 0 1 / ‖QAnalogue.qInt (q : ℂ) 2 - 1‖ ^ 2) :=
          add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left ha2_sq_lt hP2_pos)
        refine (div_lt_div_of_pos_right hnum_lt hd3).trans_eq ?_
        rw [norm_zetaRatio_two_sq, zetaRatio_apply, show (3 - 1 : ℕ) = 2 from rfl, norm_div,
          div_pow, ← zetaClunieWeight_add_norm_sq (q : ℂ) 0 2]
        field_simp [hd2.ne', hd3.ne']
        rw [← div_div, add_div (‖QAnalogue.qInt (q : ℂ) 2 - 1‖ ^ 2), div_self hd2.ne']
      | succ K hK ih =>
        have hK_ne : QAnalogue.qInt (q : ℂ) K ≠ 1 :=
          qInt_ne_one_of_re_gt hq_ne le_rfl (by omega) (hre_all (K - 1) (by omega))
        have hK1_ne : QAnalogue.qInt (q : ℂ) (K + 1) ≠ 1 :=
          qInt_ne_one_of_re_gt hq_ne le_rfl (by omega) (hre_all K (by omega))
        have hstep := sum_zetaClunieWeight_step hq_norm hf.isZetaStarlikeOfOrder (by omega)
          (zetaClunieWeight_pos zero_lt_one (hre_all K (by omega))).le hK_ne hK1_ne
        have hQ_pos : 0 < ‖zetaRatio (q : ℂ) 0 (K + 1)‖ ^ 2 := by
          rw [norm_zetaRatio_zero_ofReal hq (by omega), Nat.add_sub_cancel]
          exact sq_pos_of_pos (div_pos
            (by linarith [QCalculus.qInt_pos hq.1.le (by omega : 0 < K)])
            (qInt_sub_one_pos hq (by omega)))
        rw [Nat.add_sub_cancel, icc_succ_eq_insert (by omega),
          Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
        exact hstep.trans_lt (mul_lt_mul_of_pos_left ih hQ_pos)
    have hqn : QAnalogue.qInt (q : ℂ) n ≠ 1 :=
      qInt_ne_one_of_re_gt hq_ne le_rfl (by omega) (hre_all (n - 1) (by omega))
    have hsq : ‖taylorCoeffZero f n‖ ^ 2 < (∏ k ∈ Finset.Icc 2 n, ‖zetaRatio (q : ℂ) 0 k‖) ^ 2 := by
      rw [← Finset.prod_pow]
      exact (hf.isZetaStarlikeOfOrder.norm_taylorCoeffZero_sq_le_div hq_norm (by omega)
        hqn).trans_lt (hstrict_sum n hn3)
    exact (lt_of_pow_lt_pow_left₀ 2 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hsq).trans_eq
      (Finset.prod_congr rfl fun _ hk ↦ norm_zetaRatio_zero_ofReal hq (Finset.mem_Icc.mp hk).1)

/-- **Non-attainment of Corollary 5.4 on $S_q^*$.** For every
`q ∈ Set.Ioo 0 1` and every `n ≥ 2`, no `f ∈ IsQStarlike q` attains the product bound. -/
theorem not_exists_isQStarlike_norm_taylorCoeffZero_eq_prod {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ f : ℂ → ℂ, IsQStarlike q f ∧
      ‖taylorCoeffZero f n‖ =
        ∏ k ∈ Finset.Icc 2 n, (1 + QAnalogue.qInt q (k - 1)) / (QAnalogue.qInt q k - 1) := by
  rintro ⟨f, hf, heq⟩; exact (hf.norm_taylorCoeffZero_lt_prod hq hn).ne heq

/-- **Product coefficient bound on $S_q^*$.** For every `q ∈ Set.Ioo 0 1`, `hf : IsQStarlike q f`,
and `1 ≤ n`, `‖taylorCoeffZero f n‖ ≤ ∏_{k=2}^n (1 + [k - 1]_q) / ([k]_q - 1)`. -/
theorem IsQStarlike.norm_taylorCoeffZero_le_prod {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {f : ℂ → ℂ}
    (hf : IsQStarlike q f) {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeffZero f n‖ ≤
      ∏ k ∈ Finset.Icc 2 n, (1 + QAnalogue.qInt q (k - 1)) / (QAnalogue.qInt q k - 1) := by
  have hbd := hf.isZetaStarlikeOfOrder.norm_taylorCoeffZero_le_prod (norm_ofReal_le_one_of_Ioo hq)
    (ofReal_ne_zero.mpr hq.1.ne') ⟨le_rfl, zero_lt_one⟩ hn fun k hk ↦ by
      rw [← ofReal_qInt q k, ofReal_re]
      exact QCalculus.qInt_pos hq.1.le (by have := (Finset.mem_Icc.mp hk).1; omega)
  refine hbd.trans_eq (Finset.prod_congr rfl fun k hk ↦ ?_)
  simpa only [zetaRatio_apply] using norm_zetaRatio_zero_ofReal hq (Finset.mem_Icc.mp hk).1

/-- **Classical `q → 1⁻` limit of the $S_q^*$ product bound.** For every `1 ≤ n`, the product
bound `∏_{k=2}^n (1 + [k - 1]_q) / ([k]_q - 1)` converges to Nevanlinna's bound `n` as
`q → 1⁻`. -/
theorem tendsto_prod_qStarlike_bound_nhdsWithin_one {n : ℕ} (hn : 1 ≤ n) :
    Tendsto
      (fun q : ℝ ↦
        ∏ k ∈ Finset.Icc 2 n, (1 + QAnalogue.qInt q (k - 1)) / (QAnalogue.qInt q k - 1))
      (𝓝[<] (1 : ℝ)) (𝓝 (n : ℝ)) := by
  have hqInt_lim : ∀ m : ℕ,
      Tendsto (fun q : ℝ ↦ QAnalogue.qInt q m) (𝓝[<] (1 : ℝ)) (𝓝 (m : ℝ)) := fun m ↦ by
    have hcont : Continuous (fun q : ℝ ↦ QAnalogue.qInt q m) := by
      simp only [QAnalogue.qInt_def]; fun_prop
    simpa only [QAnalogue.qInt_one_left] using
      (hcont.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hfun : (fun q : ℝ ↦
        ∏ k ∈ Finset.Icc 2 (m + 1), (1 + QAnalogue.qInt q (k - 1)) / (QAnalogue.qInt q k - 1)) =
        fun q : ℝ ↦ ((1 + QAnalogue.qInt q m) / (QAnalogue.qInt q (m + 1) - 1)) *
          ∏ k ∈ Finset.Icc 2 m, (1 + QAnalogue.qInt q (k - 1)) / (QAnalogue.qInt q k - 1) :=
      funext fun q ↦ by
        rw [icc_succ_eq_insert (by omega),
          Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), Nat.add_sub_cancel]
    have hfac : Tendsto (fun q : ℝ ↦ (1 + QAnalogue.qInt q m) / (QAnalogue.qInt q (m + 1) - 1))
        (𝓝[<] (1 : ℝ)) (𝓝 ((1 + (m : ℝ)) / (((m + 1 : ℕ) : ℝ) - 1))) :=
      (tendsto_const_nhds.add (hqInt_lim m)).div ((hqInt_lim (m + 1)).sub tendsto_const_nhds)
        (by rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; positivity)
    have hval : (1 + (m : ℝ)) / (((m + 1 : ℕ) : ℝ) - 1) * (m : ℝ) = ((m + 1 : ℕ) : ℝ) := by
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hm_ne]; ring
    rw [hfun, ← hval]
    exact hfac.mul ih

end QStarlikeBounds

end Papers.arxiv_2508_03223
