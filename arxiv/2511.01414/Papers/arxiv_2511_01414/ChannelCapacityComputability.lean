module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelos Gkekas, Nikos A. Mitsiou, Ioannis
   Souldatos, George K. Karagiannidis, "On the Computability of Finding Capacity-Achieving
   Codes", arXiv:2511.01414 (v2), https://arxiv.org/abs/2511.01414v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import Papers.arxiv_2511_01414.RationalsAndComputables

/-!
# Computability of Single-Letter Shannon Channel Capacity

This module proves that the single-letter Shannon information capacity
`InformationTheory.infoCapacity W` of any finite discrete memoryless channel
`W : InformationTheory.DiscreteChannel (Fin M) (Fin N)` (`M, N > 0`) with computable transition
probabilities is a computable real number (`IsComputableReal (InformationTheory.infoCapacity W)`),
making the capacity-evaluation step of Appendix A of Gkekas, Mitsiou,
Souldatos, and Karagiannidis (`arXiv:2511.01414v2`) unconditionally constructive in Lean with
standard axioms:

- **Hölder-$\frac{1}{2}$ continuity of $x \mapsto -x \log x$ on $[0, 1]$**:
  `negMulLog_le_three_mul_sqrt` and `abs_negMulLog_sub_le_three_mul_sqrt` establish the uniform
  modulus $|(-x \log x) - (-y \log y)| \le 3 \sqrt{\delta}$ whenever $x, y \in [0, 1]$ and
  $|x - y| \le \delta \in (0, 1]$.
- **Simplex grid discretization**: `digit`, `gridPMF`, and `exists_grid_approx` approximate any
  input distribution $p \in \mathrm{PMF}(\mathrm{Fin}\,M)$ by a denominator-$G$ rational grid
  distribution with $\ell_\infty$ error at most $M / G$, yielding an $O(M^2 N / \sqrt{G})$
  uniform approximation to `InformationTheory.infoCapacity W`.
- **Computable rational Cauchy stream**: combining dyadic rational approximations of
  $(W\,i\,j).\mathrm{toReal}$ with polynomial Taylor approximations `negMulLogTaylorQ` and
  `log2TaylorQ`, `isComputableReal_infoCapacity` constructs a computable rational sequence
  converging rapidly to `InformationTheory.infoCapacity W`.

## Main declarations

- `negMulLog_le_two_mul_sqrt`, `negMulLog_le_three_mul_sqrt`,
  `abs_negMulLog_sub_le_three_mul_sqrt`: Hölder-$\frac{1}{2}$ modulus of `Real.negMulLog` on
  $[0, 1]$.
- `negMulLog_sub_taylor_bounds`, `log2TaylorQ`, `computable_log2TaylorQ`,
  `log2_sub_log2TaylorQ_bounds`: Taylor polynomial remainder bounds for $-x \log x$ and $\log 2$.
- `digit`, `digit_base_sum`, `gridPMF`, `exists_grid_approx`, `channelMutualInfo_grid_approx`:
  mixed-radix simplex grid discretization and channel mutual information error bound.
- `isComputableReal_infoCapacity`: computability of `InformationTheory.infoCapacity W` for any
  computable finite DMC `W`.

## Source correspondence

- `main.tex` (Section V.H and Appendix A):
  constructive verification that `Capacity` outputs a code for `infoCapacity W` whenever `W` has
  computable transition probabilities.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2511_01414

private lemma pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have h : ∑ a : α, p a = 1 := (tsum_fintype fun a ↦ p a).symm.trans p.tsum_coe
  rw [← ENNReal.toReal_sum fun a _ ↦ p.apply_ne_top a, h, ENNReal.toReal_one]

/-! ### Hölder-$\frac{1}{2}$ continuity of `Real.negMulLog` on $[0, 1]$ -/

/-- Upper bound `Real.negMulLog x ≤ 2 * Real.sqrt x` for all `x ∈ [0, 1]`. -/
theorem negMulLog_le_two_mul_sqrt {x : ℝ} (hx0 : 0 ≤ x) (_hx1 : x ≤ 1) :
    Real.negMulLog x ≤ 2 * Real.sqrt x := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp
  · have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.2 hx_pos
    have hlog := Real.log_le_sub_one_of_pos (one_div_pos.2 hsqrt_pos)
    have hlog_eq : Real.log (1 / Real.sqrt x) = -(1 / 2 * Real.log x) := by
      rw [one_div, Real.log_inv, Real.log_sqrt hx0]; ring
    rw [hlog_eq] at hlog
    have hmul : x * (-Real.log x) ≤ x * (2 * (1 / Real.sqrt x)) :=
      mul_le_mul_of_nonneg_left (by linarith) hx0
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
    have hsqrt_ne : Real.sqrt x ≠ 0 := hsqrt_pos.ne'
    have hrhs : x * (2 * (1 / Real.sqrt x)) = 2 * Real.sqrt x := by
      calc x * (2 * (1 / Real.sqrt x))
          = (Real.sqrt x * Real.sqrt x) * (2 * (1 / Real.sqrt x)) := by rw [hsq]
        _ = 2 * Real.sqrt x := by field_simp
    rw [Real.negMulLog_def]; linarith

/-- Upper bound `Real.negMulLog x ≤ 3 * Real.sqrt x` for all `x ∈ [0, 1]`. -/
theorem negMulLog_le_three_mul_sqrt {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.negMulLog x ≤ 3 * Real.sqrt x :=
  (negMulLog_le_two_mul_sqrt hx0 hx1).trans (by linarith [Real.sqrt_nonneg x])

private lemma negMulLog_sub_le_of_le {a b δ : ℝ} (hδ0 : 0 < δ) (hδa : δ ≤ a) (hab : a ≤ b)
    (hb1 : b ≤ 1) :
    |Real.negMulLog a - Real.negMulLog b| ≤ (1 + (-Real.log δ)) * (b - a) := by
  have hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt Real.negMulLog (-(1 + Real.log x)) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hδ0 (hδa.trans hx.1)
    refine ((hasDerivAt_id x).neg.mul (Real.hasDerivAt_log hx_pos.ne')).congr_deriv ?_
    have hx_ne : x ≠ 0 := hx_pos.ne'
    dsimp only [Pi.neg_apply, id_eq]; field_simp; ring
  let L : ℝ := 1 + (-Real.log δ)
  let g₁ : ℝ → ℝ := fun x ↦ L * x - Real.negMulLog x
  have hg₁_d : ∀ x ∈ Set.Icc a b, HasDerivAt g₁ (L - (-(1 + Real.log x))) x :=
    fun x hx ↦ (((hasDerivAt_id x).const_mul L).sub (hderiv x hx)).congr_deriv (by ring)
  have hg₁_mono : MonotoneOn g₁ (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun x hx ↦ (hg₁_d x hx).continuousAt.continuousWithinAt) ?_ fun x hx ↦ ?_
    · rw [interior_Icc]
      exact fun x hx ↦ (hg₁_d x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hx; rw [(hg₁_d x ⟨hx.1.le, hx.2.le⟩).deriv]
      have hlog : Real.log δ ≤ Real.log x := Real.log_le_log hδ0 (hδa.trans hx.1.le)
      dsimp only [L]; linarith
  let g₂ : ℝ → ℝ := fun x ↦ L * x + Real.negMulLog x
  have hg₂_d : ∀ x ∈ Set.Icc a b, HasDerivAt g₂ (L + (-(1 + Real.log x))) x :=
    fun x hx ↦ (((hasDerivAt_id x).const_mul L).add (hderiv x hx)).congr_deriv (by ring)
  have hg₂_mono : MonotoneOn g₂ (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun x hx ↦ (hg₂_d x hx).continuousAt.continuousWithinAt) ?_ fun x hx ↦ ?_
    · rw [interior_Icc]
      exact fun x hx ↦ (hg₂_d x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hx; rw [(hg₂_d x ⟨hx.1.le, hx.2.le⟩).deriv]
      have hx_pos : 0 < x := lt_of_lt_of_le hδ0 (hδa.trans hx.1.le)
      have hlog1 : Real.log δ ≤ Real.log x := Real.log_le_log hδ0 (hδa.trans hx.1.le)
      have hlog2 : Real.log x ≤ 0 := Real.log_nonpos hx_pos.le (hx.2.le.trans hb1)
      dsimp only [L]; linarith
  have h1 := hg₁_mono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have h2 := hg₂_mono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  dsimp only [g₁, g₂] at h1 h2
  rw [abs_le]; constructor <;> linarith

/-- Uniform Hölder-$\frac{1}{2}$ continuity of `Real.negMulLog` on `[0, 1]`. -/
theorem abs_negMulLog_sub_le_three_mul_sqrt {x y δ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hxy : |x - y| ≤ δ) :
    |Real.negMulLog x - Real.negMulLog y| ≤ 3 * Real.sqrt δ := by
  have h23 : 2 * Real.sqrt (2 * δ) ≤ 3 * Real.sqrt δ := by
    have hsq1 : (Real.sqrt (2 * δ)) ^ 2 = 2 * δ := Real.sq_sqrt (by linarith)
    have hsq2 : (Real.sqrt δ) ^ 2 = δ := Real.sq_sqrt hδ0.le
    nlinarith [Real.sqrt_nonneg (2 * δ), Real.sqrt_nonneg δ]
  have hxy_sub := abs_sub_le_iff.1 hxy
  by_cases hx_s : x ≤ δ
  · have hx_b : Real.negMulLog x ≤ 3 * Real.sqrt δ := (negMulLog_le_two_mul_sqrt hx0 hx1).trans
      ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)).trans h23)
    have hy_b : Real.negMulLog y ≤ 3 * Real.sqrt δ := (negMulLog_le_two_mul_sqrt hy0 hy1).trans
      ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)).trans h23)
    rw [abs_le]
    constructor <;> linarith [Real.negMulLog_nonneg hx0 hx1, Real.negMulLog_nonneg hy0 hy1]
  · by_cases hy_s : y ≤ δ
    · have hx_b : Real.negMulLog x ≤ 3 * Real.sqrt δ := (negMulLog_le_two_mul_sqrt hx0 hx1).trans
        ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)).trans h23)
      have hy_b : Real.negMulLog y ≤ 3 * Real.sqrt δ := (negMulLog_le_two_mul_sqrt hy0 hy1).trans
        ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)).trans h23)
      rw [abs_le]
      constructor <;> linarith [Real.negMulLog_nonneg hx0 hx1, Real.negMulLog_nonneg hy0 hy1]
    · push Not at hx_s hy_s
      have hL_nn : 0 ≤ 1 + (-Real.log δ) := by linarith [Real.log_nonpos hδ0.le hδ1]
      have hδ_sq : δ ≤ Real.sqrt δ := by
        have hsq : (Real.sqrt δ) ^ 2 = δ := Real.sq_sqrt hδ0.le
        nlinarith [Real.sqrt_nonneg δ]
      have hLδ : (1 + (-Real.log δ)) * δ ≤ 3 * Real.sqrt δ := by
        have h1 : (1 + (-Real.log δ)) * δ = δ + Real.negMulLog δ := by
          rw [Real.negMulLog_def]; ring
        linarith [negMulLog_le_two_mul_sqrt hδ0.le hδ1]
      rcases le_total x y with hle | hge
      · exact (negMulLog_sub_le_of_le hδ0 hx_s.le hle hy1).trans
          ((mul_le_mul_of_nonneg_left hxy_sub.2 hL_nn).trans hLδ)
      · rw [abs_sub_comm]
        exact (negMulLog_sub_le_of_le hδ0 hy_s.le hge hx1).trans
          ((mul_le_mul_of_nonneg_left hxy_sub.1 hL_nn).trans hLδ)

/-! ### Polynomial Taylor remainder bounds for `Real.negMulLog` and `Real.log 2` -/

private lemma mul_geom_sum_one_sub (d : ℕ) (t : ℝ) :
    t * ∑ j ∈ Finset.range d, (1 - t) ^ j = 1 - (1 - t) ^ d := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ']; ring

private lemma hasDerivAt_taylor_log_sum (d : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ∑ j ∈ Finset.range d, ((1 - x) ^ (j + 1)) / ((j + 1 : ℕ) : ℝ))
      (-∑ j ∈ Finset.range d, (1 - t) ^ j) t := by
  have hterm : ∀ j ∈ Finset.range d,
      HasDerivAt (fun x : ℝ ↦ ((1 - x) ^ (j + 1)) / ((j + 1 : ℕ) : ℝ)) (-(1 - t) ^ j) t := by
    intro j _
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by norm_num)
    have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero j)
    refine ((h1.pow (j + 1)).div_const ((j + 1 : ℕ) : ℝ)).congr_deriv ?_
    rw [Nat.add_sub_cancel]; field_simp
  have hsum := (HasDerivAt.sum hterm).congr_deriv
    (Finset.sum_neg_distrib (f := fun j ↦ (1 - t) ^ j))
  have hfun : (∑ j ∈ Finset.range d, fun x : ℝ ↦ ((1 - x) ^ (j + 1)) / ((j + 1 : ℕ) : ℝ)) =
      fun x : ℝ ↦ ∑ j ∈ Finset.range d, ((1 - x) ^ (j + 1)) / ((j + 1 : ℕ) : ℝ) :=
    funext fun x ↦ Finset.sum_apply x (Finset.range d) _
  rwa [hfun] at hsum

private lemma negLog_sub_taylor_bounds (d : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    0 ≤ -Real.log x - (∑ j ∈ Finset.range d, ((1 - x) ^ (j + 1)) / ((j + 1 : ℕ) : ℝ)) ∧
      -Real.log x - (∑ j ∈ Finset.range d, ((1 - x) ^ (j + 1)) / ((j + 1 : ℕ) : ℝ)) ≤
        ((1 - x) ^ (d + 1)) / (x * ((d + 1 : ℕ) : ℝ)) := by
  let S : ℝ → ℝ := fun t ↦ ∑ j ∈ Finset.range d, ((1 - t) ^ (j + 1)) / ((j + 1 : ℕ) : ℝ)
  let f : ℝ → ℝ := fun t ↦ -Real.log t - S t
  have hf1 : f 1 = 0 := by simp [f, S]
  have hf_d : ∀ t ∈ Set.Icc x 1, HasDerivAt f (-((1 - t) ^ d / t)) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hx0 ht.1
    refine ((Real.hasDerivAt_log ht_pos.ne').neg.sub (hasDerivAt_taylor_log_sum d t)).congr_deriv ?_
    have ht_ne : t ≠ 0 := ht_pos.ne'
    have hsum_eq : ∑ j ∈ Finset.range d, (1 - t) ^ j = (1 - (1 - t) ^ d) / t := by
      rw [eq_div_iff ht_ne, mul_comm]; exact mul_geom_sum_one_sub d t
    rw [sub_neg_eq_add, hsum_eq]; field_simp; ring
  have hf_anti : AntitoneOn f (Set.Icc x 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc x 1)
      (fun t ht ↦ (hf_d t ht).continuousAt.continuousWithinAt) ?_ fun t ht ↦ ?_
    · rw [interior_Icc]
      exact fun t ht ↦ (hf_d t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht; rw [(hf_d t ⟨ht.1.le, ht.2.le⟩).deriv]
      exact neg_nonpos.2 (div_nonneg (pow_nonneg (by linarith [ht.2]) d)
        (lt_trans hx0 ht.1).le)
  refine ⟨?_, ?_⟩
  · have hle := hf_anti ⟨le_rfl, hx1⟩ ⟨hx1, le_rfl⟩ hx1; rwa [hf1] at hle
  · let g : ℝ → ℝ := fun t ↦ f t - ((1 - t) ^ (d + 1)) / (x * ((d + 1 : ℕ) : ℝ))
    have hg1 : g 1 = 0 := by simp [g, hf1]
    have hg_d : ∀ t ∈ Set.Icc x 1, HasDerivAt g ((1 - t) ^ d * (1 / x - 1 / t)) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hx0 ht.1
      have h1t : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by norm_num)
      have hx_ne : x ≠ 0 := hx0.ne'
      have hd_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero d)
      have h2 : HasDerivAt (fun y : ℝ ↦ ((1 - y) ^ (d + 1)) / (x * ((d + 1 : ℕ) : ℝ)))
          (-((1 - t) ^ d / x)) t := by
        refine ((h1t.pow (d + 1)).div_const (x * ((d + 1 : ℕ) : ℝ))).congr_deriv ?_
        rw [Nat.add_sub_cancel]; field_simp
      refine ((hf_d t ht).sub h2).congr_deriv ?_
      have ht_ne : t ≠ 0 := ht_pos.ne'
      field_simp; ring
    have hg_mono : MonotoneOn g (Set.Icc x 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc x 1)
        (fun t ht ↦ (hg_d t ht).continuousAt.continuousWithinAt) ?_ fun t ht ↦ ?_
      · rw [interior_Icc]
        exact fun t ht ↦ (hg_d t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at ht; rw [(hg_d t ⟨ht.1.le, ht.2.le⟩).deriv]
        exact mul_nonneg (pow_nonneg (by linarith [ht.2]) d)
          (sub_nonneg.2 (one_div_le_one_div_of_le hx0 ht.1.le))
    have hle := hg_mono ⟨le_rfl, hx1⟩ ⟨hx1, le_rfl⟩ hx1; rw [hg1] at hle
    exact sub_nonpos.1 hle

/-- Uniform Taylor remainder bound for `Real.negMulLog x` on `[0, 1]`. -/
theorem negMulLog_sub_taylor_bounds {d : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ Real.negMulLog x -
        x * (∑ j ∈ Finset.range d, ((1 - x) ^ (j + 1)) / ((j + 1 : ℕ) : ℝ)) ∧
      Real.negMulLog x -
        x * (∑ j ∈ Finset.range d, ((1 - x) ^ (j + 1)) / ((j + 1 : ℕ) : ℝ)) ≤
        1 / ((d + 1 : ℕ) : ℝ) := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp only [Real.negMulLog_zero, zero_mul, sub_self, le_refl, true_and]; positivity
  · obtain ⟨h1, h2⟩ := negLog_sub_taylor_bounds d hx_pos hx1
    have hdiff : Real.negMulLog x -
        x * (∑ j ∈ Finset.range d, ((1 - x) ^ (j + 1)) / ((j + 1 : ℕ) : ℝ)) =
        x * (-Real.log x - ∑ j ∈ Finset.range d, ((1 - x) ^ (j + 1)) / ((j + 1 : ℕ) : ℝ)) := by
      rw [Real.negMulLog_def]; ring
    rw [hdiff]
    refine ⟨mul_nonneg hx_pos.le h1, (mul_le_mul_of_nonneg_left h2 hx_pos.le).trans ?_⟩
    have hx_ne : x ≠ 0 := hx_pos.ne'
    have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos d)
    have hcancel : x * (((1 - x) ^ (d + 1)) / (x * ((d + 1 : ℕ) : ℝ))) =
        ((1 - x) ^ (d + 1)) / ((d + 1 : ℕ) : ℝ) := by field_simp
    rw [hcancel]
    exact div_le_div_of_nonneg_right (pow_le_one₀ (by linarith) (by linarith)) hd_pos.le

/-- Rational finite sum helper `∑ k < M, f k` defined via `Nat.rec`. -/
def sumRangeQ (M : ℕ) (f : ℕ → ℚ) : ℚ :=
  Nat.rec 0 (fun k ih ↦ ih + f k) M

/-- `sumRangeQ M f` equals `∑ k ∈ Finset.range M, f k`. -/
theorem sumRangeQ_eq_sum (M : ℕ) (f : ℕ → ℚ) :
    sumRangeQ M f = ∑ k ∈ Finset.range M, f k := by
  induction M with
  | zero => rfl
  | succ M ih => rw [sumRangeQ, Finset.sum_range_succ, ← ih]; rfl

private lemma computable_sumRangeQ {α : Type*} [Primcodable α] {M : α → ℕ} {f : α → ℕ → ℚ}
    (hM : Computable M) (hf : Computable₂ f) :
    Computable fun a ↦ sumRangeQ (M a) (f a) := by
  have hstep : Computable fun p : α × (ℕ × ℚ) ↦ p.2.2 + f p.1 p.2.1 :=
    Computability.computable_rat_add.comp (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd))
  have hrec := Computable.nat_rec (α := α × ℕ) Computable.snd (Computable.const (0 : ℚ))
    (hstep.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂
  exact (hrec.comp (Computable.id.pair hM)).of_eq fun _ ↦ rfl

/-- Degree-`d` rational Taylor approximation to `Real.log 2 = -Real.log (1 / 2)`. -/
def log2TaylorQ (d : ℕ) : ℚ :=
  sumRangeQ d fun j ↦ ((1 / 2 : ℚ) ^ (j + 1)) / ((j + 1 : ℕ) : ℚ)

/-- `log2TaylorQ : ℕ → ℚ` is computable. -/
theorem computable_log2TaylorQ : Computable log2TaylorQ := by
  refine computable_sumRangeQ Computable.id (Computable₂.mk ?_)
  exact Computability.computable_rat_div.comp
    (Computability.computable_rat_pow.comp (Computable.const (1 / 2 : ℚ))
      (Computable.succ.comp Computable.snd))
    (Computability.computable_rat_ofNat.comp (Computable.succ.comp Computable.snd))

/-- `log2TaylorQ (d + 1)` is at least `1 / 2` for every `d : ℕ`. -/
theorem one_half_le_log2TaylorQ (d : ℕ) : (1 / 2 : ℝ) ≤ (log2TaylorQ (d + 1) : ℝ) := by
  have hmono : ∀ a b : ℕ, a ≤ b → log2TaylorQ a ≤ log2TaylorQ b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      refine ih.trans ?_
      dsimp only [log2TaylorQ, sumRangeQ]
      exact le_add_of_nonneg_right (by positivity)
  have h1 : (1 / 2 : ℚ) ≤ log2TaylorQ (d + 1) := by
    have hbase : log2TaylorQ 1 = 1 / 2 := by rw [log2TaylorQ, sumRangeQ_eq_sum]; norm_num
    rw [← hbase]; exact hmono 1 (d + 1) (Nat.le_add_left 1 d)
  have h2 : ((1 / 2 : ℚ) : ℝ) ≤ (log2TaylorQ (d + 1) : ℝ) := Rat.cast_le (K := ℝ).2 h1
  simpa using h2

/-- Approximation error `0 ≤ Real.log 2 - log2TaylorQ d ≤ 1 / 2^d` for all `d : ℕ`. -/
theorem log2_sub_log2TaylorQ_bounds (d : ℕ) :
    0 ≤ Real.log 2 - (log2TaylorQ d : ℝ) ∧
      Real.log 2 - (log2TaylorQ d : ℝ) ≤ (1 : ℝ) / ((2 : ℝ) ^ d) := by
  obtain ⟨h1, h2⟩ := negLog_sub_taylor_bounds d (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hcast : (log2TaylorQ d : ℝ) =
      ∑ j ∈ Finset.range d, ((1 - (1 / 2 : ℝ)) ^ (j + 1)) / ((j + 1 : ℕ) : ℝ) := by
    rw [log2TaylorQ, sumRangeQ_eq_sum]; push_cast
    exact Finset.sum_congr rfl fun j _ ↦ by norm_num
  have hlog2 : -Real.log (1 / 2 : ℝ) = Real.log 2 := by rw [one_div, Real.log_inv, neg_neg]
  rw [hcast, ← hlog2]
  refine ⟨h1, h2.trans ?_⟩
  have hd_ge : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := Nat.one_le_cast.2 (Nat.succ_pos d)
  have heq : ((1 - (1 / 2 : ℝ)) ^ (d + 1)) / ((1 / 2 : ℝ) * ((d + 1 : ℕ) : ℝ)) =
      ((1 : ℝ) / ((2 : ℝ) ^ d)) / ((d + 1 : ℕ) : ℝ) := by
    have hhalf : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [hhalf, pow_succ', one_div_pow]; ring
  rw [heq]
  exact div_le_self (by positivity) hd_ge

/-! ### Mixed-radix simplex grid discretization and channel mutual information bound -/

/-- `i`-th base-`B` digit `(c / B ^ i) % B` of a natural number `c`. -/
def digit (B i c : ℕ) : ℕ :=
  (c / B ^ i) % B

private lemma primrec_digit : Primrec fun z : (ℕ × ℕ) × ℕ ↦ digit z.1.1 z.1.2 z.2 := by
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact Primrec.nat_mod.comp
    (Primrec.nat_div.comp Primrec.snd (hpow.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.fst)))
    (Primrec.fst.comp Primrec.fst)

/-- Mixed-radix base-`B` representation bound and digit extraction identity. -/
theorem digit_base_sum (B : ℕ) :
    ∀ (M : ℕ) (q : ℕ → ℕ), (∀ i < M, q i < B) →
      (∑ i ∈ Finset.range M, q i * B ^ i) < B ^ M ∧
        ∀ i < M, digit B i (∑ j ∈ Finset.range M, q j * B ^ j) = q i
  | 0, _, _ => ⟨Nat.zero_lt_one, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | M + 1, q, hq => by
    have hB : 0 < B := Nat.zero_lt_of_lt (hq M (Nat.lt_succ_self _))
    obtain ⟨hS_lt, hS_dig⟩ := digit_base_sum B M q fun i hi ↦ hq i (Nat.lt_succ_of_lt hi)
    rw [Finset.sum_range_succ]
    refine ⟨?_, fun i hi ↦ ?_⟩
    · calc (∑ j ∈ Finset.range M, q j * B ^ j) + q M * B ^ M
          < B ^ M + q M * B ^ M := Nat.add_lt_add_right hS_lt _
        _ = (q M + 1) * B ^ M := by ring
        _ ≤ B * B ^ M := Nat.mul_le_mul_right _ (hq M (Nat.lt_succ_self _))
        _ = B ^ (M + 1) := (pow_succ' B M).symm
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
      · have hexp : M = i + ((M - i - 1) + 1) := by omega
        have hBM : B ^ M = (B ^ (M - i - 1) * B) * B ^ i := by
          conv_lhs => rw [hexp, pow_add, pow_succ']
          ring
        have hterm : q M * B ^ M = (q M * B ^ (M - i - 1) * B) * B ^ i := by rw [hBM]; ring
        dsimp only [digit]
        rw [hterm, Nat.add_mul_div_right _ _ (pow_pos hB i), Nat.add_mul_mod_self_right]
        exact hS_dig i hlt
      · dsimp only [digit]
        rw [Nat.add_mul_div_right _ _ (pow_pos hB _), Nat.div_eq_of_lt hS_lt, zero_add,
          Nat.mod_eq_of_lt (hq _ (Nat.lt_succ_self _))]

/-- Probability mass function on `Fin M` induced by a grid vector `q` with `∑ i < M, q i = G`. -/
noncomputable def gridPMF {M G : ℕ} (_hM : 0 < M) (hG : 0 < G) (q : ℕ → ℕ)
    (hq_sum : ∑ i ∈ Finset.range M, q i = G) : PMF (Fin M) :=
  PMF.ofFintype (fun i : Fin M ↦ ENNReal.ofReal ((q i.1 : ℝ) / (G : ℝ))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    have hsum : (∑ i : Fin M, (q i.1 : ℝ) / (G : ℝ)) = 1 := by
      rw [← Finset.sum_div, Finset.sum_fin_eq_sum_range]
      have hcast : (∑ i ∈ Finset.range M, if h : i < M then (q i : ℝ) else 0) =
          ((∑ i ∈ Finset.range M, q i : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hlt : i < M := Finset.mem_range.1 hi; simp only [hlt, ↓reduceDIte]
      rw [hcast, hq_sum, div_self (Nat.cast_ne_zero.2 hG.ne')]
    rw [hsum, ENNReal.ofReal_one])

/-- Pointwise real-valued probability of `gridPMF`. -/
theorem gridPMF_apply_toReal {M G : ℕ} (hM : 0 < M) (hG : 0 < G) (q : ℕ → ℕ)
    (hq_sum : ∑ i ∈ Finset.range M, q i = G) (i : Fin M) :
    (gridPMF hM hG q hq_sum i).toReal = (q i.1 : ℝ) / (G : ℝ) := by
  dsimp only [gridPMF]; rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (by positivity)]

/-- Any `p : PMF (Fin M)` (`M, G > 0`) is approximated within `M / G` in `ℓ_∞` by a valid
denominator-`G` simplex grid code `c < (G + 1) ^ M`. -/
theorem exists_grid_approx {M G : ℕ} (hM : 0 < M) (hG : 0 < G) (p : PMF (Fin M)) :
    ∃ (c : ℕ) (_ : c < (G + 1) ^ M)
      (hsum : ∑ i ∈ Finset.range M, digit (G + 1) i c = G),
      ∀ i : Fin M, |(p i).toReal - (gridPMF hM hG (fun k ↦ digit (G + 1) k c) hsum i).toReal| ≤
        (M : ℝ) / (G : ℝ) := by
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  have hG_pos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.2 hG
  let b : ℕ → ℕ := fun k ↦ if hk : k < M then ⌊(p ⟨k, hk⟩).toReal * (G : ℝ)⌋₊ else 0
  have hb_sum_cast : ((∑ k ∈ Finset.range M, b k : ℕ) : ℝ) =
      ∑ i : Fin M, (⌊(p i).toReal * (G : ℝ)⌋₊ : ℝ) := by
    rw [Nat.cast_sum, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hlt : i < M := Finset.mem_range.1 hi; dsimp only [b]; simp only [hlt, ↓reduceDIte]
  have hp_sum_G : (∑ i : Fin M, (p i).toReal * (G : ℝ)) = (G : ℝ) := by
    rw [← Finset.sum_mul, pmf_sum_toReal_eq_one p, one_mul]
  have hb_sum_le : ∑ k ∈ Finset.range M, b k ≤ G := by
    rw [← @Nat.cast_le ℝ, hb_sum_cast]
    exact (Finset.sum_le_sum fun _ _ ↦ Nat.floor_le (by positivity)).trans_eq hp_sum_G
  have hb_sum_gt : G < (∑ k ∈ Finset.range M, b k) + M := by
    rw [← @Nat.cast_lt ℝ, Nat.cast_add, hb_sum_cast]
    calc (G : ℝ) = ∑ i : Fin M, (p i).toReal * (G : ℝ) := hp_sum_G.symm
      _ < ∑ i : Fin M, ((⌊(p i).toReal * (G : ℝ)⌋₊ : ℝ) + 1) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun _ _ ↦ Nat.lt_floor_add_one _
      _ = (∑ i : Fin M, (⌊(p i).toReal * (G : ℝ)⌋₊ : ℝ)) + (M : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]
  let rem : ℕ := G - ∑ k ∈ Finset.range M, b k
  let q : ℕ → ℕ := fun k ↦ b k + if k = 0 then rem else 0
  have h0_mem : 0 ∈ Finset.range M := Finset.mem_range.2 hM
  have hq_sum : ∑ k ∈ Finset.range M, q k = G := by
    dsimp only [q]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range M) 0 (fun _ ↦ rem)]
    simp only [h0_mem, ↓reduceIte]; omega
  have hq_lt : ∀ k < M, q k < G + 1 := fun k hk ↦ by
    have hle := Finset.single_le_sum (f := q) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.2 hk)
    omega
  let c : ℕ := ∑ k ∈ Finset.range M, q k * (G + 1) ^ k
  obtain ⟨hc_lt, hc_dig⟩ := digit_base_sum (G + 1) M q hq_lt
  have hdig_sum : ∑ i ∈ Finset.range M, digit (G + 1) i c = G := by
    conv_rhs => rw [← hq_sum]
    exact Finset.sum_congr rfl fun i hi ↦ hc_dig i (Finset.mem_range.1 hi)
  refine ⟨c, hc_lt, hdig_sum, fun i ↦ ?_⟩
  rw [gridPMF_apply_toReal, hc_dig i.1 i.2]
  have hbi : b i.1 = ⌊(p i).toReal * (G : ℝ)⌋₊ := by
    have hi2 := i.2; dsimp only [b]; simp only [hi2, ↓reduceDIte]
  have hfl : (b i.1 : ℝ) ≤ (p i).toReal * (G : ℝ) := hbi ▸ Nat.floor_le (by positivity)
  have hlt_fl : (p i).toReal * (G : ℝ) < (b i.1 : ℝ) + 1 := hbi ▸ Nat.lt_floor_add_one _
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.2 hM
  have hrem_cast : (rem : ℝ) ≤ (M : ℝ) := Nat.cast_le.2 (by omega)
  have hdiff_G : |(p i).toReal * (G : ℝ) - (q i.1 : ℝ)| ≤ (M : ℝ) := by
    dsimp only [q]; split_ifs
    · push_cast; rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) rem]
    · push_cast; rw [abs_le]; constructor <;> linarith
  calc |(p i).toReal - (q i.1 : ℝ) / (G : ℝ)|
      = |((p i).toReal * (G : ℝ) - (q i.1 : ℝ)) / (G : ℝ)| := by
        rw [sub_div, mul_div_cancel_right₀ _ hG_pos.ne']
    _ = |(p i).toReal * (G : ℝ) - (q i.1 : ℝ)| / (G : ℝ) := by rw [abs_div, abs_of_pos hG_pos]
    _ ≤ (M : ℝ) / (G : ℝ) := div_le_div_of_nonneg_right hdiff_G hG_pos.le

/-- Quantitative channel mutual information discretization bound on `gridPMF`. -/
theorem channelMutualInfo_grid_approx {M N G : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hG : M ^ 2 ≤ G) (W : InformationTheory.DiscreteChannel (Fin M) (Fin N)) (p : PMF (Fin M))
    (q : ℕ → ℕ) (hq_sum : ∑ i ∈ Finset.range M, q i = G)
    (hpq : ∀ i : Fin M, |(p i).toReal -
      (gridPMF hM (lt_of_lt_of_le (pow_pos hM 2) hG) q hq_sum i).toReal| ≤
      (M : ℝ) / (G : ℝ)) :
    |InformationTheory.channelMutualInfo p W -
      InformationTheory.channelMutualInfo
        (gridPMF hM (lt_of_lt_of_le (pow_pos hM 2) hG) q hq_sum) W| ≤
      (2 * (3 * (M : ℝ) * (N : ℝ) + (M : ℝ) ^ 2 * (N : ℝ))) / Real.sqrt (G : ℝ) := by
  have hG_pos_nat : 0 < G := lt_of_lt_of_le (pow_pos hM 2) hG
  have hG_pos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.2 hG_pos_nat
  have hsqrt_pos : 0 < Real.sqrt (G : ℝ) := Real.sqrt_pos.2 hG_pos
  let p' := gridPMF hM hG_pos_nat q hq_sum
  let δ : ℝ := ((M : ℝ) ^ 2) / (G : ℝ)
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := (div_le_one hG_pos).2 (by exact_mod_cast hG)
  have hsqrt_δ : Real.sqrt δ = (M : ℝ) / Real.sqrt (G : ℝ) := by
    dsimp only [δ]; rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg M)]
  have hout_diff : ∀ j : Fin N,
      |(InformationTheory.channelOutputPMF p W j).toReal -
        (InformationTheory.channelOutputPMF p' W j).toReal| ≤ δ := by
    intro j
    rw [InformationTheory.toReal_channelOutputPMF_apply,
      InformationTheory.toReal_channelOutputPMF_apply, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin M, |(p i).toReal * (W i j).toReal - (p' i).toReal * (W i j).toReal|
        ≤ ∑ _i : Fin M, ((M : ℝ) / (G : ℝ)) * 1 := Finset.sum_le_sum fun i _ ↦ by
          rw [← sub_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul (hpq i) (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ j))
            ENNReal.toReal_nonneg (by positivity)
      _ = δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          dsimp only [δ]; ring
  have hH_out : |InformationTheory.pmfShannonEntropyReal (InformationTheory.channelOutputPMF p W) -
      InformationTheory.pmfShannonEntropyReal (InformationTheory.channelOutputPMF p' W)| ≤
      3 * (M : ℝ) * (N : ℝ) / Real.sqrt (G : ℝ) := by
    rw [InformationTheory.pmfShannonEntropyReal_def, InformationTheory.pmfShannonEntropyReal_def,
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j : Fin N, |Real.negMulLog (InformationTheory.channelOutputPMF p W j).toReal -
            Real.negMulLog (InformationTheory.channelOutputPMF p' W j).toReal|
        ≤ ∑ _j : Fin N, 3 * Real.sqrt δ := Finset.sum_le_sum fun j _ ↦
          abs_negMulLog_sub_le_three_mul_sqrt ENNReal.toReal_nonneg
            (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ j)) ENNReal.toReal_nonneg
            (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ j)) hδ0 hδ1 (hout_diff j)
      _ = 3 * (M : ℝ) * (N : ℝ) / Real.sqrt (G : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsqrt_δ]; ring
  have hW_ent_le : ∀ i : Fin M, InformationTheory.pmfShannonEntropyReal (W i) ≤ (N : ℝ) := by
    intro i
    have h1 := InformationTheory.pmfShannonEntropyReal_le_log_card (W i)
    rw [Fintype.card_fin] at h1
    linarith [Real.log_le_sub_one_of_pos (Nat.cast_pos.2 hN)]
  have hH_cond : |(∑ i : Fin M, (p i).toReal * InformationTheory.pmfShannonEntropyReal (W i)) -
      (∑ i : Fin M, (p' i).toReal * InformationTheory.pmfShannonEntropyReal (W i))| ≤
      (M : ℝ) ^ 2 * (N : ℝ) / Real.sqrt (G : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsum_le : (∑ i : Fin M, |(p i).toReal * InformationTheory.pmfShannonEntropyReal (W i) -
        (p' i).toReal * InformationTheory.pmfShannonEntropyReal (W i)|) ≤
        ((M : ℝ) ^ 2 * (N : ℝ)) / (G : ℝ) := by
      calc ∑ i : Fin M, |(p i).toReal * InformationTheory.pmfShannonEntropyReal (W i) -
              (p' i).toReal * InformationTheory.pmfShannonEntropyReal (W i)|
          ≤ ∑ _i : Fin M, ((M : ℝ) / (G : ℝ)) * (N : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            rw [← sub_mul, abs_mul,
              abs_of_nonneg (InformationTheory.pmfShannonEntropyReal_nonneg (W i))]
            exact mul_le_mul (hpq i) (hW_ent_le i)
              (InformationTheory.pmfShannonEntropyReal_nonneg (W i)) (by positivity)
        _ = ((M : ℝ) ^ 2 * (N : ℝ)) / (G : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    refine hsum_le.trans (div_le_div_of_nonneg_left (by positivity) hsqrt_pos ?_)
    have hG1 : (1 : ℝ) ≤ (G : ℝ) := Nat.one_le_cast.2 hG_pos_nat
    have hsq : (Real.sqrt (G : ℝ)) ^ 2 = (G : ℝ) := Real.sq_sqrt hG_pos.le
    nlinarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := (log2_sub_log2TaylorQ_bounds 1).1
    have h1 : (log2TaylorQ 1 : ℝ) = 1 / 2 := by rw [log2TaylorQ, sumRangeQ_eq_sum]; norm_num
    linarith
  have hlog2_pos : 0 < Real.log 2 := by linarith
  rw [InformationTheory.channelMutualInfo_def, InformationTheory.channelMutualInfo_def,
    ← sub_div, abs_div, abs_of_pos hlog2_pos]
  have hnum : |(InformationTheory.pmfShannonEntropyReal (InformationTheory.channelOutputPMF p W) -
        ∑ i : Fin M, (p i).toReal * InformationTheory.pmfShannonEntropyReal (W i)) -
      (InformationTheory.pmfShannonEntropyReal (InformationTheory.channelOutputPMF p' W) -
        ∑ i : Fin M, (p' i).toReal * InformationTheory.pmfShannonEntropyReal (W i))| ≤
      (3 * (M : ℝ) * (N : ℝ) + (M : ℝ) ^ 2 * (N : ℝ)) / Real.sqrt (G : ℝ) := by
    have hrearr :
        (InformationTheory.pmfShannonEntropyReal (InformationTheory.channelOutputPMF p W) -
          ∑ i : Fin M, (p i).toReal * InformationTheory.pmfShannonEntropyReal (W i)) -
        (InformationTheory.pmfShannonEntropyReal (InformationTheory.channelOutputPMF p' W) -
          ∑ i : Fin M, (p' i).toReal * InformationTheory.pmfShannonEntropyReal (W i)) =
        (InformationTheory.pmfShannonEntropyReal (InformationTheory.channelOutputPMF p W) -
          InformationTheory.pmfShannonEntropyReal (InformationTheory.channelOutputPMF p' W)) -
        ((∑ i : Fin M, (p i).toReal * InformationTheory.pmfShannonEntropyReal (W i)) -
          (∑ i : Fin M, (p' i).toReal * InformationTheory.pmfShannonEntropyReal (W i))) := by ring
    rw [hrearr, add_div]
    exact (abs_sub _ _).trans (add_le_add hH_out hH_cond)
  calc _ ≤ ((3 * (M : ℝ) * (N : ℝ) + (M : ℝ) ^ 2 * (N : ℝ)) / Real.sqrt (G : ℝ)) / Real.log 2 :=
        div_le_div_of_nonneg_right hnum hlog2_pos.le
    _ ≤ ((3 * (M : ℝ) * (N : ℝ) + (M : ℝ) ^ 2 * (N : ℝ)) / Real.sqrt (G : ℝ)) / (1 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hlog2
    _ = (2 * (3 * (M : ℝ) * (N : ℝ) + (M : ℝ) ^ 2 * (N : ℝ))) / Real.sqrt (G : ℝ) := by ring

/-! ### Computable rational approximation and computability of `infoCapacity W` -/

private def clamp01Q (u : ℚ) : ℚ :=
  if u < 0 then 0 else if 1 < u then 1 else u

private lemma computable_clamp01Q : Computable clamp01Q := by
  obtain ⟨ltBool, hltBool, hlt_eq⟩ :=
    ComputablePred.computable_iff.1 Computability.computablePred_rat_lt
  have hlt_iff : ∀ a b : ℚ, ltBool (a, b) = true ↔ a < b :=
    fun a b ↦ (iff_iff_eq.2 (congrFun hlt_eq (a, b))).symm
  refine (Computable.cond (hltBool.comp (Computable.id.pair (Computable.const 0)))
    (Computable.const 0)
    (Computable.cond (hltBool.comp ((Computable.const 1).pair Computable.id))
      (Computable.const 1) Computable.id)).of_eq fun u ↦ ?_
  dsimp only [clamp01Q]
  by_cases hu0 : u < 0
  · simp [hu0, (hlt_iff u 0).2 hu0]
  · have hb0 : ltBool (u, 0) = false := Bool.eq_false_iff.2 fun h ↦ hu0 ((hlt_iff u 0).1 h)
    by_cases hu1 : 1 < u
    · simp [hu0, hu1, hb0, (hlt_iff 1 u).2 hu1]
    · have hb1 : ltBool (1, u) = false := Bool.eq_false_iff.2 fun h ↦ hu1 ((hlt_iff 1 u).1 h)
      simp [hu0, hu1, hb0, hb1]

private lemma clamp01Q_mem_Icc (u : ℚ) : 0 ≤ (clamp01Q u : ℝ) ∧ (clamp01Q u : ℝ) ≤ 1 := by
  dsimp only [clamp01Q]; split_ifs with h1 h2
  · norm_num
  · norm_num
  · exact ⟨by exact_mod_cast not_lt.1 h1, by exact_mod_cast not_lt.1 h2⟩

private lemma abs_sub_clamp01Q_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (u : ℚ) :
    |t - (clamp01Q u : ℝ)| ≤ |t - (u : ℝ)| := by
  dsimp only [clamp01Q]; split_ifs with h1 h2
  · have hu : (u : ℝ) < 0 := by exact_mod_cast h1
    rw [Rat.cast_zero, sub_zero, abs_of_nonneg ht0, abs_of_pos (by linarith)]; linarith
  · have hu : (1 : ℝ) < (u : ℝ) := by exact_mod_cast h2
    rw [Rat.cast_one, abs_of_nonpos (by linarith), abs_of_neg (by linarith)]; linarith
  · exact le_rfl

private def negMulLogTaylorQ (d : ℕ) (u : ℚ) : ℚ :=
  clamp01Q u * sumRangeQ d fun j ↦ ((1 - clamp01Q u) ^ (j + 1)) / ((j + 1 : ℕ) : ℚ)

private lemma computable_negMulLogTaylorQ : Computable₂ negMulLogTaylorQ := by
  have hc : Computable fun p : ℕ × ℚ ↦ clamp01Q p.2 := computable_clamp01Q.comp Computable.snd
  have h1c : Computable fun p : ℕ × ℚ ↦ (1 : ℚ) - clamp01Q p.2 :=
    Computability.computable_rat_sub.comp (Computable.const 1) hc
  have hterm : Computable₂ fun (p : ℕ × ℚ) (j : ℕ) ↦
      ((1 - clamp01Q p.2) ^ (j + 1)) / ((j + 1 : ℕ) : ℚ) :=
    Computable₂.mk <| (Computability.computable_rat_div.comp
      (Computability.computable_rat_pow.comp (h1c.comp Computable.fst)
        (Computable.succ.comp Computable.snd))
      (Computability.computable_rat_ofNat.comp (Computable.succ.comp Computable.snd))).of_eq
      fun _ ↦ rfl
  exact Computable₂.mk <| (Computability.computable_rat_mul.comp hc
    (computable_sumRangeQ Computable.fst hterm)).of_eq fun _ ↦ rfl

private lemma abs_negMulLog_sub_negMulLogTaylorQ_le {t δ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (d : ℕ) (u : ℚ) (htu : |t - (u : ℝ)| ≤ δ) :
    |Real.negMulLog t - (negMulLogTaylorQ d u : ℝ)| ≤
      3 * Real.sqrt δ + 1 / ((d + 1 : ℕ) : ℝ) := by
  obtain ⟨hc0, hc1⟩ := clamp01Q_mem_Icc u
  have h1 := abs_negMulLog_sub_le_three_mul_sqrt ht0 ht1 hc0 hc1 hδ0 hδ1
    ((abs_sub_clamp01Q_le ht0 ht1 u).trans htu)
  have h2 := negMulLog_sub_taylor_bounds (d := d) hc0 hc1
  have hcast : (negMulLogTaylorQ d u : ℝ) = (clamp01Q u : ℝ) *
      ∑ j ∈ Finset.range d, ((1 - (clamp01Q u : ℝ)) ^ (j + 1)) / ((j + 1 : ℕ) : ℝ) := by
    rw [negMulLogTaylorQ, sumRangeQ_eq_sum]; push_cast; rfl
  have h2' : |Real.negMulLog (clamp01Q u : ℝ) - (negMulLogTaylorQ d u : ℝ)| ≤
      1 / ((d + 1 : ℕ) : ℝ) := by rw [hcast, abs_of_nonneg h2.1]; exact h2.2
  exact (abs_sub_le _ _ _).trans (add_le_add h1 h2')

private lemma sum_negMulLog_sub_taylorQ_le {K : ℕ} (u : Fin K → ℝ) (v : ℕ → ℚ) {δ : ℝ}
    (hu0 : ∀ j, 0 ≤ u j) (hu1 : ∀ j, u j ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (huv : ∀ j : Fin K, |u j - (v j.1 : ℝ)| ≤ δ) (d : ℕ) :
    |(∑ j : Fin K, Real.negMulLog (u j)) -
      (sumRangeQ K (fun j ↦ negMulLogTaylorQ d (v j)) : ℝ)| ≤
      (K : ℝ) * (3 * Real.sqrt δ + 1 / ((d + 1 : ℕ) : ℝ)) := by
  have hcast : (sumRangeQ K (fun j ↦ negMulLogTaylorQ d (v j)) : ℝ) =
      ∑ j : Fin K, (negMulLogTaylorQ d (v j.1) : ℝ) := by
    rw [sumRangeQ_eq_sum]; push_cast; rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hlt : j < K := Finset.mem_range.1 hj; simp only [hlt, ↓reduceDIte]
  rw [hcast, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j : Fin K, |Real.negMulLog (u j) - (negMulLogTaylorQ d (v j.1) : ℝ)|
      ≤ ∑ _j : Fin K, (3 * Real.sqrt δ + 1 / ((d + 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun j _ ↦
          abs_negMulLog_sub_negMulLogTaylorQ_le (hu0 j) (hu1 j) hδ0 hδ1 d (v j.1) (huv j)
    _ = (K : ℝ) * (3 * Real.sqrt δ + 1 / ((d + 1 : ℕ) : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma abs_div_sub_div_le {A B L₁ L₂ ε₁ ε₂ : ℝ} (hL₁ : 1 / 2 ≤ L₁) (hL₂ : 1 / 2 ≤ L₂)
    (hAB : |A - B| ≤ ε₁) (hL : |L₁ - L₂| ≤ ε₂) :
    |A / L₁ - B / L₂| ≤ 2 * ε₁ + 4 * (|A| + ε₁) * ε₂ := by
  have hL₁_pos : 0 < L₁ := by linarith
  have hL₂_pos : 0 < L₂ := by linarith
  have hid : A / L₁ - B / L₂ = (A - B) / L₁ + B * (L₂ - L₁) / (L₁ * L₂) := by field_simp; ring
  have ht1 : |(A - B) / L₁| ≤ 2 * ε₁ := by
    rw [abs_div, abs_of_pos hL₁_pos]
    exact ((div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hL₁).trans_eq
      (by ring)).trans (mul_le_mul_of_nonneg_left hAB (by norm_num))
  have hB : |B| ≤ |A| + ε₁ := by
    have h := abs_add_le A (B - A)
    have heq : A + (B - A) = B := by ring
    rw [heq, abs_sub_comm B A] at h; linarith
  have ht2 : |B * (L₂ - L₁) / (L₁ * L₂)| ≤ 4 * (|A| + ε₁) * ε₂ := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hL₁_pos hL₂_pos), abs_sub_comm L₂ L₁]
    have hprod : (1 / 4 : ℝ) ≤ L₁ * L₂ := by nlinarith
    calc |B| * |L₁ - L₂| / (L₁ * L₂)
        ≤ |B| * |L₁ - L₂| / (1 / 4) :=
          div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            (by norm_num) hprod
      _ = 4 * (|B| * |L₁ - L₂|) := by ring
      _ ≤ 4 * ((|A| + ε₁) * ε₂) := mul_le_mul_of_nonneg_left
          (mul_le_mul hB hL (abs_nonneg _) ((abs_nonneg B).trans hB)) (by norm_num)
      _ = 4 * (|A| + ε₁) * ε₂ := by ring
  rw [hid]; exact (abs_add_le _ _).trans (add_le_add ht1 ht2)

private def qMax (a b : ℚ) : ℚ := if a ≤ b then b else a

private lemma computable_qMax : Computable₂ qMax := by
  obtain ⟨leBool, hleBool, hle_eq⟩ :=
    ComputablePred.computable_iff.1 Computability.computablePred_rat_le
  have hle_iff : ∀ a b : ℚ, leBool (a, b) = true ↔ a ≤ b :=
    fun a b ↦ (iff_iff_eq.2 (congrFun hle_eq (a, b))).symm
  refine Computable₂.mk <| (Computable.cond hleBool Computable.snd Computable.fst).of_eq fun p ↦ ?_
  dsimp only [qMax]
  by_cases h : p.1 ≤ p.2
  · simp [h, (hle_iff p.1 p.2).2 h]
  · have hb : leBool p = false := Bool.eq_false_iff.2 fun h' ↦ h ((hle_iff p.1 p.2).1 h')
    simp [h, hb]

private lemma qMax_cast (a b : ℚ) : (qMax a b : ℝ) = max (a : ℝ) (b : ℝ) := by
  dsimp only [qMax]; split_ifs with h
  · exact (max_eq_right (by exact_mod_cast h)).symm
  · exact (max_eq_left (by exact_mod_cast (le_of_not_ge h))).symm

private def gridMaxQ (K : ℕ) (isValid : ℕ → Bool) (val : ℕ → ℚ) (base : ℚ) : ℚ :=
  Nat.rec base (fun k ih ↦ bif isValid k then qMax ih (val k) else ih) K

private lemma gridMaxQ_succ (K : ℕ) (isValid : ℕ → Bool) (val : ℕ → ℚ) (base : ℚ) :
    gridMaxQ (K + 1) isValid val base =
      bif isValid K then qMax (gridMaxQ K isValid val base) (val K) else
        gridMaxQ K isValid val base := rfl

private lemma gridMaxQ_le_and_mem (K : ℕ) (isValid : ℕ → Bool) (val : ℕ → ℚ) (base : ℚ) :
    base ≤ gridMaxQ K isValid val base ∧
      (∀ c < K, isValid c = true → val c ≤ gridMaxQ K isValid val base) ∧
      (gridMaxQ K isValid val base = base ∨
        ∃ c < K, isValid c = true ∧ gridMaxQ K isValid val base = val c) := by
  induction K with
  | zero => exact ⟨le_rfl, fun _ hc ↦ absurd hc (Nat.not_lt_zero _), Or.inl rfl⟩
  | succ K ih =>
    obtain ⟨hbase, hub, hmem⟩ := ih
    rw [gridMaxQ_succ]
    by_cases hK : isValid K = true
    · simp only [hK, Bool.cond_true]
      have hmax_cast := qMax_cast (gridMaxQ K isValid val base) (val K)
      have hle_l : gridMaxQ K isValid val base ≤ qMax (gridMaxQ K isValid val base) (val K) := by
        exact_mod_cast (hmax_cast ▸ le_max_left _ _)
      have hle_r : val K ≤ qMax (gridMaxQ K isValid val base) (val K) := by
        exact_mod_cast (hmax_cast ▸ le_max_right _ _)
      refine ⟨hbase.trans hle_l, fun c hc hvc ↦ ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc' | rfl
        · exact (hub c hc' hvc).trans hle_l
        · exact hle_r
      · rcases le_total (gridMaxQ K isValid val base) (val K) with hle | hge
        · exact Or.inr ⟨K, Nat.lt_succ_self K, hK,
            Rat.cast_injective ((qMax_cast _ _).trans (max_eq_right (Rat.cast_le.2 hle)))⟩
        · rw [Rat.cast_injective ((qMax_cast _ _).trans (max_eq_left (Rat.cast_le.2 hge)))]
          rcases hmem with h0 | ⟨c₁, hc₁_lt, hc₁_val, hc₁_eq⟩
          · exact Or.inl h0
          · exact Or.inr ⟨c₁, Nat.lt_succ_of_lt hc₁_lt, hc₁_val, hc₁_eq⟩
    · have hKf : isValid K = false := Bool.eq_false_iff.2 hK
      simp only [hKf, Bool.cond_false]
      refine ⟨hbase, fun c hc hvc ↦ ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc' | rfl
        · exact hub c hc' hvc
        · rw [hvc] at hK; exact absurd rfl hK
      · rcases hmem with h0 | ⟨c₁, hc₁_lt, hc₁_val, hc₁_eq⟩
        · exact Or.inl h0
        · exact Or.inr ⟨c₁, Nat.lt_succ_of_lt hc₁_lt, hc₁_val, hc₁_eq⟩

private lemma gridMaxQ_spec {K c₀ : ℕ} (hc₀ : c₀ < K) (isValid : ℕ → Bool)
    (hvalid₀ : isValid c₀ = true) (val : ℕ → ℚ) :
    (∀ c < K, isValid c = true → (val c : ℝ) ≤ (gridMaxQ K isValid val (val c₀) : ℝ)) ∧
      ∃ c < K, isValid c = true ∧ (gridMaxQ K isValid val (val c₀) : ℝ) = (val c : ℝ) := by
  obtain ⟨_, hub, hmem⟩ := gridMaxQ_le_and_mem K isValid val (val c₀)
  refine ⟨fun c hc hvc ↦ Rat.cast_le.2 (hub c hc hvc), ?_⟩
  rcases hmem with h0 | ⟨c₁, hc₁_lt, hc₁_val, hc₁_eq⟩
  · exact ⟨c₀, hc₀, hvalid₀, congrArg Rat.cast h0⟩
  · exact ⟨c₁, hc₁_lt, hc₁_val, congrArg Rat.cast hc₁_eq⟩

private lemma exists_computable_fin_vec {α : Type*} [Primcodable α] :
    ∀ {K : ℕ} (g : Fin K → α → ℚ), (∀ i, Computable (g i)) →
      ∃ v : ℕ × α → ℚ, Computable v ∧ ∀ (i : Fin K) (a : α), v (i.1, a) = g i a
  | 0, _, _ => ⟨fun _ ↦ 0, Computable.const 0, fun i ↦ Fin.elim0 i⟩
  | K + 1, g, hg => by
    obtain ⟨tail, htail_comp, htail_eq⟩ :=
      exists_computable_fin_vec (fun r a ↦ g r.succ a) (fun r ↦ hg r.succ)
    let v : ℕ × α → ℚ := fun p ↦ bif decide (p.1 = 0) then g 0 p.2 else tail (p.1 - 1, p.2)
    have hv_comp : Computable v :=
      Computable.cond (Primrec.eq.decide.to_comp.comp Computable.fst (Computable.const 0))
        ((hg 0).comp Computable.snd)
        (htail_comp.comp ((Primrec.nat_sub.to_comp.comp Computable.fst
          (Computable.const 1)).pair Computable.snd))
    refine ⟨v, hv_comp, fun i a ↦ ?_⟩
    refine Fin.cases ?_ (fun r ↦ ?_) i <;> simp [v, htail_eq]

private lemma exists_computable_table_nat {M N : ℕ}
    (f : Fin M → Fin N → ℕ → ℚ) (hf : ∀ i j, Computable (f i j)) :
    ∃ w : ℕ × (ℕ × ℕ) → ℚ, Computable w ∧
      ∀ (i : Fin M) (j : Fin N) (k : ℕ), w (i.1, (j.1, k)) = f i j k := by
  choose rows hrows_comp hrows_eq using fun i ↦ exists_computable_fin_vec (f i) (hf i)
  obtain ⟨w, hw_comp, hw_eq⟩ := exists_computable_fin_vec rows hrows_comp
  exact ⟨w, hw_comp, fun i j k ↦ (hw_eq i (j.1, k)).trans (hrows_eq i j k)⟩

private def pRatQ (G c i : ℕ) : ℚ := (digit (G + 1) i c : ℚ) / (G : ℚ)
private def outProbQ (M : ℕ) (wFn : ℕ × (ℕ × ℕ) → ℚ) (G c k j : ℕ) : ℚ :=
  sumRangeQ M fun i ↦ pRatQ G c i * wFn (i, (j, k))
private def outEntQ (M N : ℕ) (wFn : ℕ × (ℕ × ℕ) → ℚ) (G c k d : ℕ) : ℚ :=
  sumRangeQ N fun j ↦ negMulLogTaylorQ d (outProbQ M wFn G c k j)
private def rowEntQ (N : ℕ) (wFn : ℕ × (ℕ × ℕ) → ℚ) (i k d : ℕ) : ℚ :=
  sumRangeQ N fun j ↦ negMulLogTaylorQ d (wFn (i, (j, k)))
private def condEntQ (M N : ℕ) (wFn : ℕ × (ℕ × ℕ) → ℚ) (G c k d : ℕ) : ℚ :=
  sumRangeQ M fun i ↦ pRatQ G c i * rowEntQ N wFn i k d
private def mutInfoApproxQ (M N : ℕ) (wFn : ℕ × (ℕ × ℕ) → ℚ) (G k d d₂ c : ℕ) : ℚ :=
  (outEntQ M N wFn G c k d - condEntQ M N wFn G c k d) / log2TaylorQ (d₂ + 1)
private def digitSumN (M G c : ℕ) : ℕ :=
  Nat.rec 0 (fun i ih ↦ ih + digit (G + 1) i c) M

private lemma digitSumN_eq (M G c : ℕ) :
    digitSumN M G c = ∑ i ∈ Finset.range M, digit (G + 1) i c := by
  induction M with
  | zero => rfl
  | succ M ih => rw [digitSumN, Finset.sum_range_succ, ← ih]; rfl

private lemma primrec_digitSumN (M : ℕ) : Primrec₂ (digitSumN M) := by
  have hstep : Primrec₂ fun (p : ℕ × ℕ) (q : ℕ × ℕ) ↦ q.2 + digit (p.1 + 1) q.1 p.2 :=
    Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (primrec_digit.comp (((Primrec.succ.comp (Primrec.fst.comp Primrec.fst)).pair
        (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.fst)))
  exact Primrec₂.mk <|
    (Primrec.nat_rec' (Primrec.const M) (Primrec.const 0) hstep).of_eq fun _ ↦ rfl

private lemma computable_mutInfoApproxQ (M N : ℕ) {wFn : ℕ × (ℕ × ℕ) → ℚ}
    (hwFn : Computable wFn) :
    Computable fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦
      mutInfoApproxQ M N wFn p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2 := by
  have hdigit : Computable fun p : (ℕ × ℕ) × ℕ ↦ digit (p.1.1 + 1) p.2 p.1.2 :=
    (primrec_digit.comp (((Primrec.succ.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd).pair
      (Primrec.snd.comp Primrec.fst))).to_comp
  have hpRat : Computable fun p : (ℕ × ℕ) × ℕ ↦ pRatQ p.1.1 p.1.2 p.2 :=
    (Computability.computable_rat_div.comp
      (Computability.computable_rat_ofNat.comp hdigit)
      (Computability.computable_rat_ofNat.comp (Computable.fst.comp Computable.fst))).of_eq
      fun _ ↦ rfl
  have houtProb : Computable fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦
      outProbQ M wFn p.1.1.1 p.1.1.2 p.1.2 p.2 := by
    refine computable_sumRangeQ (Computable.const M) (Computable₂.mk ?_)
    exact (Computability.computable_rat_mul.comp
      (hpRat.comp ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair Computable.snd))
      (hwFn.comp (Computable.snd.pair ((Computable.snd.comp Computable.fst).pair
        (Computable.snd.comp (Computable.fst.comp Computable.fst)))))).of_eq fun _ ↦ rfl
  have houtEnt : Computable fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦
      outEntQ M N wFn p.1.1 p.1.2 p.2.1 p.2.2 := by
    refine computable_sumRangeQ (Computable.const N) (Computable₂.mk ?_)
    exact (computable_negMulLogTaylorQ.comp
      (Computable.snd.comp (Computable.snd.comp Computable.fst))
      (houtProb.comp (((Computable.fst.comp Computable.fst).pair
        (Computable.fst.comp (Computable.snd.comp Computable.fst))).pair Computable.snd))).of_eq
      fun _ ↦ rfl
  have hrowEnt : Computable fun p : ℕ × (ℕ × ℕ) ↦ rowEntQ N wFn p.1 p.2.1 p.2.2 := by
    refine computable_sumRangeQ (Computable.const N) (Computable₂.mk ?_)
    exact (computable_negMulLogTaylorQ.comp
      (Computable.snd.comp (Computable.snd.comp Computable.fst))
      (hwFn.comp ((Computable.fst.comp Computable.fst).pair (Computable.snd.pair
        (Computable.fst.comp (Computable.snd.comp Computable.fst)))))).of_eq fun _ ↦ rfl
  have hcondEnt : Computable fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦
      condEntQ M N wFn p.1.1 p.1.2 p.2.1 p.2.2 := by
    refine computable_sumRangeQ (Computable.const M) (Computable₂.mk ?_)
    exact (Computability.computable_rat_mul.comp
      (hpRat.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))
      (hrowEnt.comp (Computable.snd.pair (Computable.snd.comp Computable.fst)))).of_eq
      fun _ ↦ rfl
  let arg : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ → (ℕ × ℕ) × (ℕ × ℕ) :=
    fun p ↦ ((p.1.1.1, p.2), (p.1.1.2, p.1.2.1))
  have harg : Computable arg :=
    ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair Computable.snd).pair
      ((Computable.snd.comp (Computable.fst.comp Computable.fst)).pair
        (Computable.fst.comp (Computable.snd.comp Computable.fst)))
  have hsub : Computable fun p ↦
      outEntQ M N wFn (arg p).1.1 (arg p).1.2 (arg p).2.1 (arg p).2.2 -
        condEntQ M N wFn (arg p).1.1 (arg p).1.2 (arg p).2.1 (arg p).2.2 :=
    (Computability.computable_rat_sub.comp (houtEnt.comp harg) (hcondEnt.comp harg)).of_eq
      fun _ ↦ rfl
  exact (Computability.computable_rat_div.comp hsub
    (computable_log2TaylorQ.comp
      (Computable.succ.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))))).of_eq
    fun _ ↦ rfl

private lemma mutInfoApproxQ_err {M N n G c : ℕ} (hM : 0 < M) (hN : 0 < N) (hG : 0 < G)
    (W : InformationTheory.DiscreteChannel (Fin M) (Fin N))
    (fApprox : Fin M → Fin N → ℕ → ℚ)
    (hf_err : ∀ (i : Fin M) (j : Fin N) (k : ℕ),
      |(W i j).toReal - (fApprox i j k : ℝ)| < (1 : ℝ) / ((2 : ℝ) ^ k))
    (wFn : ℕ × (ℕ × ℕ) → ℚ)
    (hwFn_eq : ∀ (i : Fin M) (j : Fin N) (k : ℕ), wFn (i.1, (j.1, k)) = fApprox i j k)
    (hsum : ∑ i ∈ Finset.range M, digit (G + 1) i c = G) :
    |InformationTheory.channelMutualInfo (gridPMF hM hG (fun i ↦ digit (G + 1) i c) hsum) W -
      (mutInfoApproxQ M N wFn G (2 * (n + (6 + M + N))) (2 ^ (n + (6 + M + N)))
        (n + (5 + N)) c : ℝ)| ≤ (1 : ℝ) / ((2 : ℝ) ^ (n + 2)) := by
  let p' := gridPMF hM hG (fun i ↦ digit (G + 1) i c) hsum
  let s := n + (6 + M + N)
  let k := 2 * s
  let d := 2 ^ s
  let d₂ := n + (5 + N)
  let δ : ℝ := (1 : ℝ) / ((2 : ℝ) ^ k)
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have hsqrt_δ : Real.sqrt δ = (1 : ℝ) / ((2 : ℝ) ^ s) := by
    have hpow : (2 : ℝ) ^ k = ((2 : ℝ) ^ s) ^ 2 := by dsimp only [k]; rw [mul_comm, pow_mul]
    dsimp only [δ]
    rw [hpow, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity)]
  have hd_le : 1 / ((d + 1 : ℕ) : ℝ) ≤ (1 : ℝ) / ((2 : ℝ) ^ s) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast Nat.le_succ (2 ^ s))
  have hstep_b : (N : ℝ) * (3 * Real.sqrt δ + 1 / ((d + 1 : ℕ) : ℝ)) ≤
      4 * (N : ℝ) / ((2 : ℝ) ^ s) := by
    calc (N : ℝ) * (3 * Real.sqrt δ + 1 / ((d + 1 : ℕ) : ℝ))
        ≤ (N : ℝ) * (3 * ((1 : ℝ) / ((2 : ℝ) ^ s)) + (1 : ℝ) / ((2 : ℝ) ^ s)) :=
          mul_le_mul_of_nonneg_left (by rw [hsqrt_δ]; linarith) (Nat.cast_nonneg N)
      _ = 4 * (N : ℝ) / ((2 : ℝ) ^ s) := by ring
  have hout_prob_err : ∀ j : Fin N,
      |(InformationTheory.channelOutputPMF p' W j).toReal -
        (outProbQ M wFn G c k j.1 : ℝ)| ≤ δ := by
    intro j
    rw [InformationTheory.toReal_channelOutputPMF_apply]
    have hcast : (outProbQ M wFn G c k j.1 : ℝ) =
        ∑ i : Fin M, (p' i).toReal * (fApprox i j k : ℝ) := by
      dsimp only [outProbQ, pRatQ]; rw [sumRangeQ_eq_sum]; push_cast
      rw [Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hlt : i < M := Finset.mem_range.1 hi
      simp only [hlt, ↓reduceDIte, hwFn_eq ⟨i, hlt⟩ j k]
      dsimp only [p']; rw [gridPMF_apply_toReal]
    rw [hcast, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin M, |(p' i).toReal * (W i j).toReal - (p' i).toReal * (fApprox i j k : ℝ)|
        ≤ ∑ i : Fin M, (p' i).toReal * δ := Finset.sum_le_sum fun i _ ↦ by
          rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left (hf_err i j k).le ENNReal.toReal_nonneg
      _ = δ := by rw [← Finset.sum_mul, pmf_sum_toReal_eq_one p', one_mul]
  have hout_ent_err : |InformationTheory.pmfShannonEntropyReal
      (InformationTheory.channelOutputPMF p' W) - (outEntQ M N wFn G c k d : ℝ)| ≤
      4 * (N : ℝ) / ((2 : ℝ) ^ s) := by
    rw [InformationTheory.pmfShannonEntropyReal_def]
    exact (sum_negMulLog_sub_taylorQ_le
      (fun j ↦ (InformationTheory.channelOutputPMF p' W j).toReal)
      (fun j ↦ outProbQ M wFn G c k j) (fun _ ↦ ENNReal.toReal_nonneg)
      (fun j ↦ ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ j))
      hδ0 hδ1 hout_prob_err d).trans hstep_b
  have hrow_ent_err : ∀ i : Fin M,
      |InformationTheory.pmfShannonEntropyReal (W i) - (rowEntQ N wFn i.1 k d : ℝ)| ≤
        4 * (N : ℝ) / ((2 : ℝ) ^ s) := by
    intro i
    rw [InformationTheory.pmfShannonEntropyReal_def]
    have h := sum_negMulLog_sub_taylorQ_le (fun j ↦ (W i j).toReal)
      (fun j ↦ wFn (i.1, (j, k))) (fun _ ↦ ENNReal.toReal_nonneg)
      (fun j ↦ ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ j))
      hδ0 hδ1 (fun j ↦ by rw [hwFn_eq i j k]; exact (hf_err i j k).le) d
    exact h.trans hstep_b
  have hcond_ent_err :
      |(∑ i : Fin M, (p' i).toReal * InformationTheory.pmfShannonEntropyReal (W i)) -
        (condEntQ M N wFn G c k d : ℝ)| ≤ 4 * (N : ℝ) / ((2 : ℝ) ^ s) := by
    have hcast : (condEntQ M N wFn G c k d : ℝ) =
        ∑ i : Fin M, (p' i).toReal * (rowEntQ N wFn i.1 k d : ℝ) := by
      dsimp only [condEntQ, pRatQ]; rw [sumRangeQ_eq_sum]; push_cast
      rw [Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hlt : i < M := Finset.mem_range.1 hi
      simp only [hlt, ↓reduceDIte]; dsimp only [p']; rw [gridPMF_apply_toReal]
    rw [hcast, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin M, |(p' i).toReal * InformationTheory.pmfShannonEntropyReal (W i) -
            (p' i).toReal * (rowEntQ N wFn i.1 k d : ℝ)|
        ≤ ∑ i : Fin M, (p' i).toReal * (4 * (N : ℝ) / ((2 : ℝ) ^ s)) :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_left (hrow_ent_err i) ENNReal.toReal_nonneg
      _ = 4 * (N : ℝ) / ((2 : ℝ) ^ s) := by
          rw [← Finset.sum_mul, pmf_sum_toReal_eq_one p', one_mul]
  let A : ℝ := InformationTheory.pmfShannonEntropyReal (InformationTheory.channelOutputPMF p' W) -
    ∑ i : Fin M, (p' i).toReal * InformationTheory.pmfShannonEntropyReal (W i)
  let B : ℝ := (outEntQ M N wFn G c k d - condEntQ M N wFn G c k d : ℝ)
  have hAB : |A - B| ≤ (1 : ℝ) / ((2 : ℝ) ^ (n + 4)) := by
    have hrearr : A - B =
        (InformationTheory.pmfShannonEntropyReal (InformationTheory.channelOutputPMF p' W) -
          (outEntQ M N wFn G c k d : ℝ)) -
        ((∑ i : Fin M, (p' i).toReal * InformationTheory.pmfShannonEntropyReal (W i)) -
          (condEntQ M N wFn G c k d : ℝ)) := by dsimp only [A, B]; ring
    have h8N : 8 * (N : ℝ) / ((2 : ℝ) ^ s) ≤ (1 : ℝ) / ((2 : ℝ) ^ (n + 4)) := by
      have hN_pow : 8 * N ≤ 2 ^ (M + 2 + N) := by
        have h1 : N < 2 ^ N := Nat.lt_two_pow_self
        have h2 : 8 * N ≤ 2 ^ (N + 3) := by rw [pow_add]; omega
        exact h2.trans (Nat.pow_le_pow_right (by decide) (by omega))
      have hs_split : (2 : ℝ) ^ s = (2 : ℝ) ^ (n + 4) * (2 : ℝ) ^ (M + 2 + N) := by
        have hs_eq : s = (n + 4) + (M + 2 + N) := by dsimp [s]; omega
        rw [hs_eq, pow_add]
      rw [hs_split, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have hcast : 8 * (N : ℝ) ≤ (2 : ℝ) ^ (M + 2 + N) := by exact_mod_cast hN_pow
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (n + 4)]
    rw [hrearr]
    exact (abs_sub _ _).trans ((add_le_add hout_ent_err hcond_ent_err).trans
      ((by ring : 4 * (N : ℝ) / ((2 : ℝ) ^ s) + 4 * (N : ℝ) / ((2 : ℝ) ^ s) =
        8 * (N : ℝ) / ((2 : ℝ) ^ s)).trans_le h8N))
  have hA_abs : |A| ≤ (N : ℝ) := by
    have hout_nn := InformationTheory.pmfShannonEntropyReal_nonneg
      (InformationTheory.channelOutputPMF p' W)
    have hout_le : InformationTheory.pmfShannonEntropyReal
        (InformationTheory.channelOutputPMF p' W) ≤ (N : ℝ) := by
      have h1 := InformationTheory.pmfShannonEntropyReal_le_log_card
        (InformationTheory.channelOutputPMF p' W)
      rw [Fintype.card_fin] at h1
      linarith [Real.log_le_sub_one_of_pos (Nat.cast_pos.2 hN)]
    have hcond_nn :
        0 ≤ ∑ i : Fin M, (p' i).toReal * InformationTheory.pmfShannonEntropyReal (W i) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg ENNReal.toReal_nonneg
        (InformationTheory.pmfShannonEntropyReal_nonneg (W i))
    have hcond_le :
        (∑ i : Fin M, (p' i).toReal * InformationTheory.pmfShannonEntropyReal (W i)) ≤ (N : ℝ) := by
      calc ∑ i : Fin M, (p' i).toReal * InformationTheory.pmfShannonEntropyReal (W i)
          ≤ ∑ i : Fin M, (p' i).toReal * (N : ℝ) := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (by
              have h1 := InformationTheory.pmfShannonEntropyReal_le_log_card (W i)
              rw [Fintype.card_fin] at h1
              linarith [Real.log_le_sub_one_of_pos (Nat.cast_pos.2 hN)]) ENNReal.toReal_nonneg
        _ = (N : ℝ) := by rw [← Finset.sum_mul, pmf_sum_toReal_eq_one p', one_mul]
    rw [abs_le]; constructor <;> linarith
  have hL₁ : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := (log2_sub_log2TaylorQ_bounds 1).1
    have h1 : (log2TaylorQ 1 : ℝ) = 1 / 2 := by rw [log2TaylorQ, sumRangeQ_eq_sum]; norm_num
    linarith
  have hL_diff : |Real.log 2 - (log2TaylorQ (d₂ + 1) : ℝ)| ≤ (1 : ℝ) / ((2 : ℝ) ^ (d₂ + 1)) := by
    have hb := log2_sub_log2TaylorQ_bounds (d₂ + 1)
    rw [abs_of_nonneg hb.1]; exact hb.2
  have hmut_eq : InformationTheory.channelMutualInfo p' W = A / Real.log 2 := rfl
  have happrox_eq : (mutInfoApproxQ M N wFn G k d d₂ c : ℝ) =
      B / (log2TaylorQ (d₂ + 1) : ℝ) := by dsimp only [mutInfoApproxQ, B]; push_cast; rfl
  rw [hmut_eq, happrox_eq]
  refine (abs_div_sub_div_le hL₁ (one_half_le_log2TaylorQ d₂) hAB hL_diff).trans ?_
  have hAB1 : (1 : ℝ) / ((2 : ℝ) ^ (n + 4)) ≤ 1 :=
    div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have hN1_pow : 4 * (N + 1) ≤ 2 ^ (N + 2) := by
    have h1 : N < 2 ^ N := Nat.lt_two_pow_self; rw [pow_add]; omega
  have hd2_split : (2 : ℝ) ^ (d₂ + 1) = (2 : ℝ) ^ (n + 4) * (2 : ℝ) ^ (N + 2) := by
    have hd2_eq : d₂ + 1 = (n + 4) + (N + 2) := by dsimp [d₂]; omega
    rw [hd2_eq, pow_add]
  have ht1 : 2 * ((1 : ℝ) / ((2 : ℝ) ^ (n + 4))) = (1 : ℝ) / ((2 : ℝ) ^ (n + 3)) := by
    rw [pow_succ']; ring
  have ht2 : 4 * (|A| + (1 : ℝ) / ((2 : ℝ) ^ (n + 4))) * ((1 : ℝ) / ((2 : ℝ) ^ (d₂ + 1))) ≤
      (1 : ℝ) / ((2 : ℝ) ^ (n + 3)) := by
    calc 4 * (|A| + (1 : ℝ) / ((2 : ℝ) ^ (n + 4))) * ((1 : ℝ) / ((2 : ℝ) ^ (d₂ + 1)))
        ≤ 4 * ((N : ℝ) + 1) * ((1 : ℝ) / ((2 : ℝ) ^ (d₂ + 1))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
            (by positivity)
      _ ≤ (1 : ℝ) / ((2 : ℝ) ^ (n + 4)) := by
          rw [mul_one_div, hd2_split, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          have hcast : 4 * ((N : ℝ) + 1) ≤ (2 : ℝ) ^ (N + 2) := by exact_mod_cast hN1_pow
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (n + 4)]
      _ ≤ (1 : ℝ) / ((2 : ℝ) ^ (n + 3)) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity)
            (pow_le_pow_right₀ (by norm_num) (by omega))
  linarith [show (1 : ℝ) / ((2 : ℝ) ^ (n + 3)) + (1 : ℝ) / ((2 : ℝ) ^ (n + 3)) =
    (1 : ℝ) / ((2 : ℝ) ^ (n + 2)) by rw [pow_succ']; ring]

private lemma exists_computable_rat_seq {α : ℝ} (hα : IsComputableReal α) :
    ∃ q : ℕ → ℚ, Computable q ∧ ∀ n : ℕ, |α - (q n : ℝ)| < (1 : ℝ) / ((2 : ℝ) ^ n) := by
  obtain ⟨p, hp, hmem⟩ := Weihrauch.Representation.isComputablePoint_iff.1
    ((isComputableReal_iff_isComputablePoint α).1 hα)
  let q : ℕ → ℚ := fun n ↦ Denumerable.ofNat ℚ (p (n + 1))
  refine ⟨q, (Computable.ofNat ℚ).comp (hp.comp (Computable.succ.comp Computable.id)), fun n ↦ ?_⟩
  have herr := Computability.abs_sub_ofNat_le_of_mem_cauchyRepReal hmem (n + 1)
  have herr' : |α - (q n : ℝ)| ≤ (1 : ℝ) / ((2 : ℝ) ^ (n + 1)) := by
    refine herr.trans_eq ?_; rw [zpow_neg, zpow_natCast, inv_eq_one_div]
  have hpow_lt : (2 : ℝ) ^ n < (2 : ℝ) ^ (n + 1) := by
    rw [pow_succ']; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
  exact herr'.trans_lt (one_div_lt_one_div_of_lt (by positivity) hpow_lt)

private lemma isComputableReal_of_rat_seq {α : ℝ} (q : ℕ → ℚ) (hq : Computable q)
    (hbnd : ∀ n : ℕ, |α - (q n : ℝ)| < (1 : ℝ) / ((2 : ℝ) ^ n)) :
    IsComputableReal α := by
  let p : ℕ → ℕ := fun m ↦ @Encodable.encode ℚ Primcodable.toEncodable (q (m + 1))
  have hp : Computable p := Computable.encode.comp (hq.comp (Computable.succ.comp Computable.id))
  refine (isComputableReal_iff_isComputablePoint α).2
    (Weihrauch.Representation.isComputablePoint_iff.2
      ⟨p, hp, Computability.mem_cauchyRepReal_of_abs_sub_le fun m ↦ ?_⟩)
  have hden : Denumerable.ofNat ℚ (p m) = q (m + 1) := Denumerable.ofNat_encode (q (m + 1))
  rw [hden, show -((m : ℤ) + 1) = -((m + 1 : ℕ) : ℤ) by omega,
    zpow_neg, zpow_natCast, inv_eq_one_div]
  exact (hbnd (m + 1)).le

private lemma computable_gridMaxQ {K : ℕ → ℕ} {isValid : ℕ → ℕ → Bool}
    {val : ℕ → ℕ → ℚ} {base : ℕ → ℚ}
    (hK : Computable K) (hisValid : Computable fun p : ℕ × ℕ ↦ isValid p.1 p.2)
    (hval : Computable fun p : ℕ × ℕ ↦ val p.1 p.2) (hbase : Computable base) :
    Computable fun n ↦ gridMaxQ (K n) (isValid n) (val n) (base n) := by
  have hqmax : Computable fun p : ℕ × (ℕ × ℚ) ↦ qMax p.2.2 (val p.1 p.2.1) :=
    (computable_qMax.comp (Computable.snd.comp Computable.snd)
      (hval.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))).of_eq fun _ ↦ rfl
  have hstep : Computable fun p : ℕ × (ℕ × ℚ) ↦
      bif isValid p.1 p.2.1 then qMax p.2.2 (val p.1 p.2.1) else p.2.2 :=
    Computable.cond
      (hisValid.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))
      hqmax (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec hK hbase hstep.to₂).of_eq fun _ ↦ rfl

private def rGrid (M N n : ℕ) : ℕ := 2 ^ (n + 5) * (M + 1) ^ 2 * (N + 1)
private def gGrid (M N n : ℕ) : ℕ := (rGrid M N n) ^ 2
private def kGrid (M N n : ℕ) : ℕ := 2 * (n + (6 + M + N))
private def dGrid (M N n : ℕ) : ℕ := 2 ^ (n + (6 + M + N))
private def d2Grid (N n : ℕ) : ℕ := n + (5 + N)
private def isValidGrid (M N n c : ℕ) : Bool := decide (digitSumN M (gGrid M N n) c = gGrid M N n)
private def capRatApprox (M N : ℕ) (wFn : ℕ × (ℕ × ℕ) → ℚ) (n : ℕ) : ℚ :=
  gridMaxQ ((gGrid M N n + 1) ^ M) (isValidGrid M N n)
    (mutInfoApproxQ M N wFn (gGrid M N n) (kGrid M N n) (dGrid M N n) (d2Grid N n))
    (mutInfoApproxQ M N wFn (gGrid M N n) (kGrid M N n) (dGrid M N n) (d2Grid N n) (gGrid M N n))

private lemma computable_capRatApprox (M N : ℕ) {wFn : ℕ × (ℕ × ℕ) → ℚ}
    (hwFn : Computable wFn) : Computable (capRatApprox M N wFn) := by
  have idN : Primrec (fun n : ℕ ↦ n) := Primrec.id
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hrG : Primrec (rGrid M N) := Primrec.nat_mul.comp (Primrec.nat_mul.comp
    (hpow.comp (.const 2) (Primrec.nat_add.comp idN (.const 5)))
    (.const ((M + 1) ^ 2))) (.const (N + 1))
  have hgN : Primrec (gGrid M N) := hpow.comp hrG (.const 2)
  have hkN : Primrec (kGrid M N) :=
    Primrec.nat_mul.comp (.const 2) (Primrec.nat_add.comp idN (.const (6 + M + N)))
  have hdN : Primrec (dGrid M N) :=
    hpow.comp (.const 2) (Primrec.nat_add.comp idN (.const (6 + M + N)))
  have hd2N : Primrec (d2Grid N) := Primrec.nat_add.comp idN (.const (5 + N))
  have hmut : Computable fun p : ℕ × ℕ ↦
      mutInfoApproxQ M N wFn (gGrid M N p.1) (kGrid M N p.1) (dGrid M N p.1) (d2Grid N p.1) p.2 :=
    ((computable_mutInfoApproxQ M N hwFn).comp ((((hgN.to_comp.comp Computable.fst).pair
      (hkN.to_comp.comp Computable.fst)).pair
      ((hdN.to_comp.comp Computable.fst).pair
        (hd2N.to_comp.comp Computable.fst))).pair Computable.snd)).of_eq fun _ ↦ rfl
  have hisValid : Computable fun p : ℕ × ℕ ↦ isValidGrid M N p.1 p.2 :=
    (Primrec.eq.decide.comp ((primrec_digitSumN M).comp (hgN.comp Primrec.fst) Primrec.snd)
      (hgN.comp Primrec.fst)).to_comp
  exact computable_gridMaxQ
    ((hpow.comp (Primrec.succ.comp hgN) (.const M)).to_comp) hisValid hmut
    ((hmut.comp (Computable.id.pair hgN.to_comp)).of_eq fun _ ↦ rfl)

/-- **Computability of single-letter Shannon channel capacity**: for every finite discrete channel
`W : DiscreteChannel (Fin M) (Fin N)` (`M, N > 0`) whose transition probabilities `(W i j).toReal`
are computable real numbers, `InformationTheory.infoCapacity W` is a computable real number. -/
theorem isComputableReal_infoCapacity {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    {W : InformationTheory.DiscreteChannel (Fin M) (Fin N)}
    (hW : ∀ i j, IsComputableReal (W i j).toReal) :
    IsComputableReal (InformationTheory.infoCapacity W) := by
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  choose fApprox hf_comp hf_err using fun i j ↦ exists_computable_rat_seq (hW i j)
  obtain ⟨wFn, hwFn_comp, hwFn_eq⟩ := exists_computable_table_nat (M := M) (N := N) fApprox hf_comp
  refine isComputableReal_of_rat_seq (capRatApprox M N wFn)
    (computable_capRatApprox M N hwFn_comp) fun n ↦ ?_
  let r := rGrid M N n
  let G := gGrid M N n
  have hr_pos : 0 < r := by dsimp [r, rGrid]; positivity
  have hG_pos : 0 < G := by dsimp [G, gGrid]; positivity
  have hM_le_r : M ≤ r := by
    calc M ≤ M + 1 := Nat.le_succ M
      _ ≤ (M + 1) ^ 2 := by nlinarith
      _ = 1 * (M + 1) ^ 2 * 1 := by ring
      _ ≤ 2 ^ (n + 5) * (M + 1) ^ 2 * (N + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.one_le_pow _ _ (by decide)) le_rfl)
            (Nat.le_add_left 1 N)
  have hM2_le_G : M ^ 2 ≤ G := by dsimp [G, gGrid]; exact Nat.pow_le_pow_left hM_le_r 2
  let qBase : ℕ → ℕ := fun i ↦ if i = 0 then G else 0
  have h0_mem : 0 ∈ Finset.range M := Finset.mem_range.2 hM
  have hqBase_sum : ∑ i ∈ Finset.range M, qBase i = G := by
    dsimp only [qBase]
    rw [Finset.sum_ite_eq' (Finset.range M) 0 (fun _ ↦ G)]
    simp only [h0_mem, ↓reduceIte]
  have hqBase_lt : ∀ i < M, qBase i < G + 1 := fun i _ ↦ by
    dsimp only [qBase]; split_ifs <;> omega
  have hG_eq_sum : G = ∑ i ∈ Finset.range M, qBase i * (G + 1) ^ i := by
    rw [Finset.sum_eq_single 0]
    · simp [qBase]
    · intro i _ hi; simp [qBase, hi]
    · intro h0; exact absurd h0_mem h0
  obtain ⟨hG_lt_K, hG_dig⟩ := digit_base_sum (G + 1) M qBase hqBase_lt
  rw [← hG_eq_sum] at hG_lt_K hG_dig
  have hvalid_G : isValidGrid M N n G = true := by
    dsimp only [isValidGrid]; rw [decide_eq_true_iff, digitSumN_eq]
    change ∑ i ∈ Finset.range M, digit (G + 1) i G = G
    conv_rhs => rw [← hqBase_sum]
    exact Finset.sum_congr rfl fun i hi ↦ hG_dig i (Finset.mem_range.1 hi)
  let valFn :=
    mutInfoApproxQ M N wFn G (2 * (n + (6 + M + N))) (2 ^ (n + (6 + M + N))) (n + (5 + N))
  have hcap_eq : capRatApprox M N wFn n =
      gridMaxQ ((G + 1) ^ M) (isValidGrid M N n) valFn (valFn G) := rfl
  obtain ⟨hub, c₁, hc₁_lt, hc₁_val, hc₁_eq⟩ :=
    gridMaxQ_spec hG_lt_K (isValidGrid M N n) hvalid_G valFn
  have hsum₁ : ∑ i ∈ Finset.range M, digit (G + 1) i c₁ = G := by
    dsimp only [isValidGrid] at hc₁_val; rwa [decide_eq_true_iff, digitSumN_eq] at hc₁_val
  have herr₁ : |InformationTheory.channelMutualInfo
      (gridPMF hM hG_pos (fun i ↦ digit (G + 1) i c₁) hsum₁) W - (valFn c₁ : ℝ)| ≤
      (1 : ℝ) / ((2 : ℝ) ^ (n + 2)) :=
    mutInfoApproxQ_err (n := n) hM hN hG_pos W fApprox hf_err wFn hwFn_eq hsum₁
  have hupper : (capRatApprox M N wFn n : ℝ) ≤ InformationTheory.infoCapacity W +
      (1 : ℝ) / ((2 : ℝ) ^ (n + 2)) := by
    rw [hcap_eq, hc₁_eq]
    linarith [(abs_sub_le_iff.1 herr₁).2, InformationTheory.channelMutualInfo_le_infoCapacity
      (gridPMF hM hG_pos (fun i ↦ digit (G + 1) i c₁) hsum₁) W]
  obtain ⟨p₀, hp₀_opt⟩ := InformationTheory.optimalInputSet_nonempty W
  rw [InformationTheory.mem_optimalInputSet_iff] at hp₀_opt
  obtain ⟨c₂, hc₂_lt, hsum₂, hp₀_grid⟩ := exists_grid_approx hM hG_pos p₀
  have hc₂_val : isValidGrid M N n c₂ = true := by
    dsimp only [isValidGrid]; rw [decide_eq_true_iff, digitSumN_eq]; exact hsum₂
  have herr₂ : |InformationTheory.channelMutualInfo
      (gridPMF hM hG_pos (fun i ↦ digit (G + 1) i c₂) hsum₂) W - (valFn c₂ : ℝ)| ≤
      (1 : ℝ) / ((2 : ℝ) ^ (n + 2)) :=
    mutInfoApproxQ_err (n := n) hM hN hG_pos W fApprox hf_err wFn hwFn_eq hsum₂
  have hgrid_err := channelMutualInfo_grid_approx hM hN hM2_le_G W p₀
    (fun i ↦ digit (G + 1) i c₂) hsum₂ hp₀_grid
  have hgrid_bound : (2 * (3 * (M : ℝ) * (N : ℝ) + (M : ℝ) ^ 2 * (N : ℝ))) / Real.sqrt (G : ℝ) ≤
      (1 : ℝ) / ((2 : ℝ) ^ (n + 2)) := by
    have hsqrt_G : Real.sqrt (G : ℝ) = (r : ℝ) := by
      dsimp only [G, gGrid]; rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg r)]
    rw [hsqrt_G]
    have hnum_le : 2 * (3 * (M : ℝ) * (N : ℝ) + (M : ℝ) ^ 2 * (N : ℝ)) ≤
        8 * (((M + 1 : ℕ) : ℝ) ^ 2 * ((N + 1 : ℕ) : ℝ)) := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.2 hM
      have hM_le : (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hN_le : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hsq : (M : ℝ) ^ 2 ≤ ((M + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      have hlin : (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      have ht1 : (M : ℝ) * (N : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ 2 * ((N + 1 : ℕ) : ℝ) :=
        mul_le_mul hlin hN_le (Nat.cast_nonneg N) (sq_nonneg _)
      have ht2 : (M : ℝ) ^ 2 * (N : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ 2 * ((N + 1 : ℕ) : ℝ) :=
        mul_le_mul hsq hN_le (Nat.cast_nonneg N) (sq_nonneg _)
      linarith
    have h25 : (2 : ℝ) ^ (n + 5) = 8 * (2 : ℝ) ^ (n + 2) := by
      have : n + 5 = (n + 2) + 3 := by omega
      rw [this, pow_add]; norm_num; ring
    have hr_cast :
        (r : ℝ) = (8 * (2 : ℝ) ^ (n + 2)) * (((M + 1 : ℕ) : ℝ) ^ 2 * ((N + 1 : ℕ) : ℝ)) := by
      dsimp only [r, rGrid]; push_cast; rw [h25]; ring
    rw [hr_cast, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact (mul_le_mul_of_nonneg_right hnum_le (by positivity)).trans_eq (by ring)
  have hlower : InformationTheory.infoCapacity W - (1 : ℝ) / ((2 : ℝ) ^ (n + 1)) ≤
      (capRatApprox M N wFn n : ℝ) := by
    have h1 := (abs_sub_le_iff.1 hgrid_err).1
    have h2 := (abs_sub_le_iff.1 herr₂).1
    have h3 : (valFn c₂ : ℝ) ≤ (capRatApprox M N wFn n : ℝ) := by
      rw [hcap_eq]; exact hub c₂ hc₂_lt hc₂_val
    have hpmf_eq :
        gridPMF hM (lt_of_lt_of_le (pow_pos hM 2) hM2_le_G) (fun i ↦ digit (G + 1) i c₂) hsum₂ =
          gridPMF hM hG_pos (fun i ↦ digit (G + 1) i c₂) hsum₂ := rfl
    rw [hp₀_opt] at h1; rw [hpmf_eq] at h1
    linarith [show (1 : ℝ) / ((2 : ℝ) ^ (n + 2)) + (1 : ℝ) / ((2 : ℝ) ^ (n + 2)) =
      (1 : ℝ) / ((2 : ℝ) ^ (n + 1)) by rw [pow_succ']; ring]
  have hpow_lt : (2 : ℝ) ^ n < (2 : ℝ) ^ (n + 1) := by
    rw [pow_succ']; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
  have hlt_pow : (1 : ℝ) / ((2 : ℝ) ^ (n + 1)) < (1 : ℝ) / ((2 : ℝ) ^ n) :=
    one_div_lt_one_div_of_lt (by positivity) hpow_lt
  have hstep_le : (1 : ℝ) / ((2 : ℝ) ^ (n + 2)) ≤ (1 : ℝ) / ((2 : ℝ) ^ (n + 1)) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [abs_lt]; constructor <;> linarith

end Papers.arxiv_2511_01414
