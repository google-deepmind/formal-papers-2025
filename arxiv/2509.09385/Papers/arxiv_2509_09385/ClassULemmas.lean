module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milutin Obradović and Nikola Tuneski,
   "Symmetric Toeplitz determinants of some classes of univalent functions",
   arXiv:2509.09385 (v1), https://arxiv.org/abs/2509.09385v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.SchlichtSubclasses.Subclasses
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicHankel

import Mathlib.Analysis.Complex.RemovableSingularity
import Papers.arxiv_2509_09385.Defs

/-!
# Class $\mathcal{U}$ Coefficient Identities, Lemma 1(b), and Lemma 2 (`arXiv:2509.09385v1`)

Formalizes the Taylor-coefficient formulas Eq. (5) and Schur-type derivative coefficient
bounds Eq. (6) from Lemma 1 together with Lemma 2(a), Lemma 2(c), and
the conditional form of Lemma 2(b) for `PaperLib.Complex.IsAksentievClassU` from
M. Obradović and N. Tuneski (`MN_2025_3_v1.tex`).

## Main declarations

- `Papers.arxiv_2509_09385.taylorCoeffZero_deriv_eq`:
  Taylor coefficient shift `a_n(ω') = (n + 1) a_{n+1}(ω)`.
- `Papers.arxiv_2509_09385.taylorCoeffZero_three_eq_of_dslope_inv_eq`,
  `Papers.arxiv_2509_09385.taylorCoeffZero_four_eq_of_dslope_inv_eq`,
  `Papers.arxiv_2509_09385.taylorCoeffZero_five_eq_of_dslope_inv_eq`,
  `Papers.arxiv_2509_09385.taylorCoeffZero_three_four_five_eq_of_div_eq`:
  exact Eq. (5) expressions for $a_3, a_4, a_5$ in terms of $a_2$ and $c_1, c_2, c_3$.
- `Papers.arxiv_2509_09385.norm_taylorCoeffZero_one_le_of_norm_deriv_le`,
  `Papers.arxiv_2509_09385.norm_taylorCoeffZero_two_le_of_norm_deriv_le`,
  `Papers.arxiv_2509_09385.norm_taylorCoeffZero_three_le_of_norm_deriv_le`,
  `Papers.arxiv_2509_09385.exists_omega_coeff_bounds_of_isAksentievClassU`:
  Schur-type bounds Eq. (6) (via `PaperLib.Complex.schwarzPick_norm_deriv_zero_le_one_sub_sq`
  and `PaperLib.Complex.carlson_norm_taylorCoeffZero_two_le`) and bundled Lemma 1 representation for
  `PaperLib.Complex.IsAksentievClassU`.
- `Papers.arxiv_2509_09385.norm_taylorHankelDet_two_two_le_of_isAksentievClassU`,
  `Papers.arxiv_2509_09385.norm_taylorHankelDet_two_three_le_of_two_eq_zero_of_isAksentievClassU`,
  `Papers.arxiv_2509_09385.norm_taylorHankelDet_two_three_le_of_three_le_of_isAksentievClassU`:
  Lemma 2(a), Lemma 2(c), and conditional Lemma 2(b) on `Complex.taylorHankelDet`.

## Source correspondence

- Section 1, Lemma 1 (Eqs. (5)–(6)):
  `taylorCoeffZero_{three,four,five}_eq_of_dslope_inv_eq`,
  `taylorCoeffZero_three_four_five_eq_of_div_eq`,
  `norm_taylorCoeffZero_{one,two,three}_le_of_norm_deriv_le`,
  `exists_omega_coeff_bounds_of_isAksentievClassU`.
- Section 1, Lemma 2:
  `norm_taylorHankelDet_two_two_le_of_isAksentievClassU`,
  `norm_taylorHankelDet_two_three_le_of_three_le_of_isAksentievClassU`,
  `norm_taylorHankelDet_two_three_le_of_two_eq_zero_of_isAksentievClassU`.

## Formalization Notes

See `README.md#formalization-notes`. Note that Lemma 2(b) states
$|H_{2,3}(f)| \le 1.4946575\ldots$, while the paper's proof of Theorem 1(v) uses the sharper
bound `≤ 1.4846576` proved conditionally in
`norm_taylorHankelDet_two_three_le_of_three_le_of_isAksentievClassU`.
-/

public section

namespace Papers.arxiv_2509_09385

open Complex Filter Metric Set Topology PaperLib.Complex

/-! ### Taylor coefficient identities and Schur-type coefficient bounds (Lemma 1) -/

section CoefficientBounds

private lemma taylorCoeffZero_const (c : ℂ) (n : ℕ) :
    taylorCoeffZero (fun _ ↦ c) n = if n = 0 then c else 0 := by
  cases n with | zero => simp [taylorCoeffZero_def] | succ k =>
    simp [taylorCoeffZero_def, iteratedDeriv_succ']

private lemma taylorCoeffZero_sub {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (n : ℕ) :
    taylorCoeffZero (fun z ↦ f z - g z) n = taylorCoeffZero f n - taylorCoeffZero g n :=
  taylorCoeffZero_eq_of_hasSum_on_ball (a := fun k ↦ taylorCoeffZero f k - taylorCoeffZero g k)
    (fun _ hz ↦ ((hasSum_taylorCoeffZero_mul_pow hf hz).sub
      (hasSum_taylorCoeffZero_mul_pow hg hz)).congr_fun fun _ ↦ by ring) n

private lemma taylorCoeffZero_const_mul {f : ℂ → ℂ} (c : ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (n : ℕ) :
    taylorCoeffZero (fun z ↦ c * f z) n = c * taylorCoeffZero f n :=
  taylorCoeffZero_eq_of_hasSum_on_ball (a := fun k ↦ c * taylorCoeffZero f k)
    (fun _ hz ↦ ((hasSum_taylorCoeffZero_mul_pow hf hz).mul_left c).congr_fun fun _ ↦ by ring) n

private lemma taylorCoeffZero_id_mul_succ {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (n : ℕ) :
    taylorCoeffZero (fun z ↦ z * h z) (n + 1) = taylorCoeffZero h n := by
  let a : ℕ → ℂ := fun k ↦ match k with | 0 => 0 | m + 1 => taylorCoeffZero h m
  exact taylorCoeffZero_eq_of_hasSum_on_ball (a := a) (fun z hz ↦ by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, a, pow_zero, zero_mul, sub_zero]
    exact ((hasSum_taylorCoeffZero_mul_pow hh hz).mul_left z).congr_fun fun m ↦ by
      rw [pow_succ]; ring) (n + 1)

private lemma taylorCoeffZero_mul {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (n : ℕ) :
    taylorCoeffZero (fun z ↦ f z * g z) n =
      ∑ i ∈ Finset.range (n + 1), taylorCoeffZero f i * taylorCoeffZero g (n - i) := by
  have h0 : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self one_pos)
  rw [taylorCoeffZero_def, iteratedDeriv_fun_mul ((hf.contDiffOn isOpen_ball).contDiffAt h0)
    ((hg.contDiffOn isOpen_ball).contDiffAt h0), Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hne_i : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hne_sub : ((n - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne_n : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hcast : ((n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ)) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [taylorCoeffZero_def, taylorCoeffZero_def]; field_simp [hne_i, hne_sub, hne_n]
  rw [show (n.choose i : ℂ) * iteratedDeriv i f 0 * iteratedDeriv (n - i) g 0 *
      (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
    ((n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ)) *
      (iteratedDeriv i f 0 * iteratedDeriv (n - i) g 0) by ring, hcast]; ring

/-- Shift identity linking the `n`-th Taylor coefficient of `deriv ω` to the `(n + 1)`-th Taylor
coefficient of `ω`. -/
theorem taylorCoeffZero_deriv_eq (ω : ℂ → ℂ) (n : ℕ) :
    taylorCoeffZero (deriv ω) n = ((n + 1 : ℕ) : ℂ) * taylorCoeffZero ω (n + 1) := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, ← iteratedDeriv_succ', Nat.factorial_succ,
    Nat.cast_mul]
  field_simp [show ((n + 1 : ℕ) : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]

private lemma taylorCoeffZero_three_four_five_of_dslope_inv_eq {f ω : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hω0 : ω 0 = 0)
    (hrep : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (dslope f 0 z)⁻¹ = 1 - taylorCoeffZero f 2 * z - z * ω z) :
    taylorCoeffZero f 3 = taylorCoeffZero f 2 ^ 2 + taylorCoeffZero ω 1 ∧
      taylorCoeffZero f 4 = taylorCoeffZero ω 2 + 2 * taylorCoeffZero f 2 * taylorCoeffZero ω 1 +
        taylorCoeffZero f 2 ^ 3 ∧
      taylorCoeffZero f 5 = taylorCoeffZero ω 3 + 2 * taylorCoeffZero f 2 * taylorCoeffZero ω 2 +
        taylorCoeffZero ω 1 ^ 2 + 3 * taylorCoeffZero f 2 ^ 2 * taylorCoeffZero ω 1 +
        taylorCoeffZero f 2 ^ 4 := by
  let g : ℂ → ℂ := dslope f 0
  let q : ℂ → ℂ := fun z ↦ 1 - taylorCoeffZero f 2 * z - z * ω z
  have hid : DifferentiableOn ℂ (fun z : ℂ ↦ z) (Metric.ball 0 1) := differentiableOn_id
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := hf.differentiableOn_dslope
  have hdiff1 : DifferentiableOn ℂ (fun z : ℂ ↦ 1 - taylorCoeffZero f 2 * z) (Metric.ball 0 1) :=
    (differentiableOn_const 1).sub ((differentiableOn_const _).fun_mul hid)
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) := hdiff1.sub (hid.fun_mul hω_diff)
  have hg_coeff : ∀ k : ℕ, taylorCoeffZero g k = taylorCoeffZero f (k + 1) := fun k ↦ by
    have heq : (fun z ↦ z * g z) = f := funext fun z ↦ (hf.eq_mul_dslope z).symm
    simpa [heq] using (taylorCoeffZero_id_mul_succ hg_diff k).symm
  have hq_coeff : ∀ k : ℕ, taylorCoeffZero q (k + 1) =
      -(if k = 0 then taylorCoeffZero f 2 else 0) - taylorCoeffZero ω k := fun k ↦ by
    have hid_c : taylorCoeffZero (fun z : ℂ ↦ z) (k + 1) = if k = 0 then 1 else 0 := by
      rw [show (fun z : ℂ ↦ z) = fun z ↦ z * 1 from funext fun z ↦ (mul_one z).symm,
        taylorCoeffZero_id_mul_succ (differentiableOn_const (1 : ℂ)) k, taylorCoeffZero_const]
    rw [show q = fun z ↦ (1 - taylorCoeffZero f 2 * z) - z * ω z from rfl,
      taylorCoeffZero_sub hdiff1 (hid.fun_mul hω_diff),
      taylorCoeffZero_sub (differentiableOn_const 1) ((differentiableOn_const _).fun_mul hid),
      taylorCoeffZero_const, taylorCoeffZero_const_mul _ hid, hid_c,
      taylorCoeffZero_id_mul_succ hω_diff k]
    cases k <;> simp
  have hg0 : taylorCoeffZero g 0 = 1 := by rw [taylorCoeffZero_zero]; exact hf.dslope_zero
  have hq0 : taylorCoeffZero q 0 = 1 := by simp [q, taylorCoeffZero_zero]
  have hωc0 : taylorCoeffZero ω 0 = 0 := by simp [taylorCoeffZero_zero, hω0]
  have hq1 : taylorCoeffZero q 1 = -taylorCoeffZero f 2 := by simpa [hωc0] using hq_coeff 0
  have hq2 : taylorCoeffZero q 2 = -taylorCoeffZero ω 1 := by simpa using hq_coeff 1
  have hq3 : taylorCoeffZero q 3 = -taylorCoeffZero ω 2 := by simpa using hq_coeff 2
  have hq4 : taylorCoeffZero q 4 = -taylorCoeffZero ω 3 := by simpa using hq_coeff 3
  have hprod_coeff : ∀ n : ℕ, 1 ≤ n → taylorCoeffZero (fun z ↦ g z * q z) n = 0 := fun n hn ↦ by
    have hprod : Set.EqOn (fun z ↦ g z * q z) (fun _ ↦ 1) (Metric.ball 0 1) := fun z hz ↦
      (eq_ne_zero_and_mul_eq_one_of_dslope_inv hf hω_diff hrep z hz).2
    rw [taylorCoeffZero_def, (hprod.eventuallyEq_of_mem
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).iteratedDeriv_eq, ← taylorCoeffZero_def,
      taylorCoeffZero_const]
    simp [Nat.one_le_iff_ne_zero.mp hn]
  have hn2 := hprod_coeff 2 (by decide)
  rw [taylorCoeffZero_mul hg_diff hq_diff 2, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero] at hn2
  simp only [zero_add, hg0, hq0, hq1, hq2, hg_coeff 1, hg_coeff 2] at hn2
  have ha3 : taylorCoeffZero f 3 = taylorCoeffZero f 2 ^ 2 + taylorCoeffZero ω 1 := by
    linear_combination hn2
  have hn3 := hprod_coeff 3 (by decide)
  rw [taylorCoeffZero_mul hg_diff hq_diff 3, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hn3
  simp only [zero_add, hg0, hq0, hq1, hq2, hq3, hg_coeff 1, hg_coeff 2, hg_coeff 3, ha3] at hn3
  have ha4 : taylorCoeffZero f 4 =
      taylorCoeffZero ω 2 + 2 * taylorCoeffZero f 2 * taylorCoeffZero ω 1 +
        taylorCoeffZero f 2 ^ 3 := by linear_combination hn3
  have hn4 := hprod_coeff 4 (by decide)
  rw [taylorCoeffZero_mul hg_diff hq_diff 4, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero] at hn4
  simp only [zero_add, hg0, hq0, hq1, hq2, hq3, hq4, hg_coeff 1, hg_coeff 2, hg_coeff 3,
    hg_coeff 4, ha3, ha4] at hn4
  exact ⟨ha3, ha4, by linear_combination hn4⟩

/-- Formula `a_3 = a_2^2 + c_1` from `(dslope f 0 z)⁻¹ = 1 - a_2 z - z ω(z)`. -/
theorem taylorCoeffZero_three_eq_of_dslope_inv_eq {f ω : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1)) (hω0 : ω 0 = 0)
    (hrep : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (dslope f 0 z)⁻¹ = 1 - taylorCoeffZero f 2 * z - z * ω z) :
    taylorCoeffZero f 3 = taylorCoeffZero f 2 ^ 2 + taylorCoeffZero ω 1 :=
  (taylorCoeffZero_three_four_five_of_dslope_inv_eq hf hω_diff hω0 hrep).1

/-- Formula `a_4 = c_2 + 2 a_2 c_1 + a_2^3` from `(dslope f 0 z)⁻¹ = 1 - a_2 z - z ω(z)`. -/
theorem taylorCoeffZero_four_eq_of_dslope_inv_eq {f ω : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1)) (hω0 : ω 0 = 0)
    (hrep : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (dslope f 0 z)⁻¹ = 1 - taylorCoeffZero f 2 * z - z * ω z) :
    taylorCoeffZero f 4 =
      taylorCoeffZero ω 2 + 2 * taylorCoeffZero f 2 * taylorCoeffZero ω 1 +
        taylorCoeffZero f 2 ^ 3 :=
  (taylorCoeffZero_three_four_five_of_dslope_inv_eq hf hω_diff hω0 hrep).2.1

/-- Formula `a_5 = c_3 + 2 a_2 c_2 + c_1^2 + 3 a_2^2 c_1 + a_2^4` from
`(dslope f 0 z)⁻¹ = 1 - a_2 z - z ω(z)`. -/
theorem taylorCoeffZero_five_eq_of_dslope_inv_eq {f ω : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1)) (hω0 : ω 0 = 0)
    (hrep : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (dslope f 0 z)⁻¹ = 1 - taylorCoeffZero f 2 * z - z * ω z) :
    taylorCoeffZero f 5 =
      taylorCoeffZero ω 3 + 2 * taylorCoeffZero f 2 * taylorCoeffZero ω 2 +
        taylorCoeffZero ω 1 ^ 2 + 3 * taylorCoeffZero f 2 ^ 2 * taylorCoeffZero ω 1 +
        taylorCoeffZero f 2 ^ 4 :=
  (taylorCoeffZero_three_four_five_of_dslope_inv_eq hf hω_diff hω0 hrep).2.2

/-- Lemma 1 (Eq. (5)) in punctured-disc form: formulas for `a_3, a_4, a_5` from
`z / f z = 1 - a_2 z - z ω(z)` on `Metric.ball 0 1 \ {0}`. -/
theorem taylorCoeffZero_three_four_five_eq_of_div_eq {f ω : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1)) (hω0 : ω 0 = 0)
    (hrep : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
      z / f z = 1 - taylorCoeffZero f 2 * z - z * ω z) :
    taylorCoeffZero f 3 = taylorCoeffZero f 2 ^ 2 + taylorCoeffZero ω 1 ∧
      taylorCoeffZero f 4 = taylorCoeffZero ω 2 + 2 * taylorCoeffZero f 2 * taylorCoeffZero ω 1 +
        taylorCoeffZero f 2 ^ 3 ∧
      taylorCoeffZero f 5 = taylorCoeffZero ω 3 + 2 * taylorCoeffZero f 2 * taylorCoeffZero ω 2 +
        taylorCoeffZero ω 1 ^ 2 + 3 * taylorCoeffZero f 2 ^ 2 * taylorCoeffZero ω 1 +
        taylorCoeffZero f 2 ^ 4 := by
  refine taylorCoeffZero_three_four_five_of_dslope_inv_eq hf hω_diff hω0 fun z hz ↦ ?_
  by_cases hz0 : z = 0
  · subst hz0; rw [hf.dslope_zero]; simp
  · rw [hf.dslope_eq_div hz0, inv_div]; exact hrep z hz hz0

private lemma norm_taylorCoeffZero_one_two_three_of_norm_deriv_le {ω : ℂ → ℂ}
    (hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hω_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv ω z‖ ≤ 1) :
    ‖taylorCoeffZero ω 1‖ ≤ 1 ∧
      ‖taylorCoeffZero ω 2‖ ≤ (1 / 2 : ℝ) * (1 - ‖taylorCoeffZero ω 1‖ ^ 2) ∧
      ‖taylorCoeffZero ω 3‖ ≤ (1 / 3 : ℝ) *
        (1 - ‖taylorCoeffZero ω 1‖ ^ 2 -
          4 * ‖taylorCoeffZero ω 2‖ ^ 2 / (1 + ‖taylorCoeffZero ω 1‖)) := by
  let ψ : ℂ → ℂ := deriv ω
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) := hω_diff.deriv isOpen_ball
  have hc₁_le : ‖taylorCoeffZero ω 1‖ ≤ 1 := by
    rw [taylorCoeffZero_one]; exact hω_deriv 0 (mem_ball_self one_pos)
  have hψ0 : ψ 0 = taylorCoeffZero ω 1 := (taylorCoeffZero_one ω).symm
  have hψ1 : deriv ψ 0 = 2 * taylorCoeffZero ω 2 := by
    rw [← taylorCoeffZero_one ψ]; simpa using taylorCoeffZero_deriv_eq ω 1
  have hψ2 : taylorCoeffZero ψ 2 = 3 * taylorCoeffZero ω 3 := by
    simpa using taylorCoeffZero_deriv_eq ω 2
  have hsp := schwarzPick_norm_deriv_zero_le_one_sub_sq hψ_diff hω_deriv
  rw [hψ0, hψ1, norm_mul, Complex.norm_ofNat] at hsp
  have hc₂_le : ‖taylorCoeffZero ω 2‖ ≤ (1 / 2 : ℝ) * (1 - ‖taylorCoeffZero ω 1‖ ^ 2) := by
    linarith
  have hcarl := carlson_norm_taylorCoeffZero_two_le hψ_diff hω_deriv
  rw [hψ0, hψ2, hψ1, norm_mul, Complex.norm_ofNat, norm_mul, Complex.norm_ofNat, mul_pow] at hcarl
  have h1px : 0 < 1 + ‖taylorCoeffZero ω 1‖ := by linarith [norm_nonneg (taylorCoeffZero ω 1)]
  have hc₃_mul : (1 + ‖taylorCoeffZero ω 1‖) * (3 * ‖taylorCoeffZero ω 3‖) ≤
      (1 + ‖taylorCoeffZero ω 1‖) *
        (1 - ‖taylorCoeffZero ω 1‖ ^ 2 -
          4 * ‖taylorCoeffZero ω 2‖ ^ 2 / (1 + ‖taylorCoeffZero ω 1‖)) := by
    have heq : (1 + ‖taylorCoeffZero ω 1‖) *
        (1 - ‖taylorCoeffZero ω 1‖ ^ 2 -
          4 * ‖taylorCoeffZero ω 2‖ ^ 2 / (1 + ‖taylorCoeffZero ω 1‖)) =
        (1 - ‖taylorCoeffZero ω 1‖ ^ 2) * (1 + ‖taylorCoeffZero ω 1‖) -
          (2 : ℝ) ^ 2 * ‖taylorCoeffZero ω 2‖ ^ 2 := by
      field_simp [h1px.ne']; ring
    linarith
  have hc₃_le : 3 * ‖taylorCoeffZero ω 3‖ ≤
      1 - ‖taylorCoeffZero ω 1‖ ^ 2 -
        4 * ‖taylorCoeffZero ω 2‖ ^ 2 / (1 + ‖taylorCoeffZero ω 1‖) :=
    le_of_mul_le_mul_left hc₃_mul h1px
  exact ⟨hc₁_le, hc₂_le, by linarith⟩

/-- First coefficient bound `|c_1| ≤ 1` for holomorphic `ω` on `Metric.ball 0 1` with
`‖deriv ω z‖ ≤ 1`. -/
theorem norm_taylorCoeffZero_one_le_of_norm_deriv_le {ω : ℂ → ℂ}
    (hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hω_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv ω z‖ ≤ 1) : ‖taylorCoeffZero ω 1‖ ≤ 1 :=
  (norm_taylorCoeffZero_one_two_three_of_norm_deriv_le hω_diff hω_deriv).1

/-- Second coefficient bound `|c_2| ≤ (1 - |c_1|^2) / 2` for holomorphic `ω` on
`Metric.ball 0 1` with `‖deriv ω z‖ ≤ 1`. -/
theorem norm_taylorCoeffZero_two_le_of_norm_deriv_le {ω : ℂ → ℂ}
    (hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hω_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv ω z‖ ≤ 1) :
    ‖taylorCoeffZero ω 2‖ ≤ (1 / 2 : ℝ) * (1 - ‖taylorCoeffZero ω 1‖ ^ 2) :=
  (norm_taylorCoeffZero_one_two_three_of_norm_deriv_le hω_diff hω_deriv).2.1

/-- Third coefficient bound `|c_3| ≤ (1 - |c_1|^2 - 4 |c_2|^2 / (1 + |c_1|)) / 3` for holomorphic
`ω` on `Metric.ball 0 1` with `‖deriv ω z‖ ≤ 1`. -/
theorem norm_taylorCoeffZero_three_le_of_norm_deriv_le {ω : ℂ → ℂ}
    (hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hω_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv ω z‖ ≤ 1) :
    ‖taylorCoeffZero ω 3‖ ≤ (1 / 3 : ℝ) *
      (1 - ‖taylorCoeffZero ω 1‖ ^ 2 -
        4 * ‖taylorCoeffZero ω 2‖ ^ 2 / (1 + ‖taylorCoeffZero ω 1‖)) :=
  (norm_taylorCoeffZero_one_two_three_of_norm_deriv_le hω_diff hω_deriv).2.2

/-- Bundled representation and coefficient bounds for any `f ∈ PaperLib.Complex.IsAksentievClassU`
(Lemma 1). -/
theorem exists_omega_coeff_bounds_of_isAksentievClassU {f : ℂ → ℂ} (hf : IsAksentievClassU f) :
    ∃ ω : ℂ → ℂ, DifferentiableOn ℂ ω (Metric.ball 0 1) ∧ ω 0 = 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ω z‖ < 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv ω z‖ ≤ 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, (dslope f 0 z)⁻¹ = 1 - taylorCoeffZero f 2 * z - z * ω z) ∧
      taylorCoeffZero f 3 = taylorCoeffZero f 2 ^ 2 + taylorCoeffZero ω 1 ∧
      taylorCoeffZero f 4 = taylorCoeffZero ω 2 + 2 * taylorCoeffZero f 2 * taylorCoeffZero ω 1 +
        taylorCoeffZero f 2 ^ 3 ∧
      taylorCoeffZero f 5 = taylorCoeffZero ω 3 + 2 * taylorCoeffZero f 2 * taylorCoeffZero ω 2 +
        taylorCoeffZero ω 1 ^ 2 + 3 * taylorCoeffZero f 2 ^ 2 * taylorCoeffZero ω 1 +
        taylorCoeffZero f 2 ^ 4 ∧
      ‖taylorCoeffZero ω 1‖ ≤ 1 ∧
      ‖taylorCoeffZero ω 2‖ ≤ (1 / 2 : ℝ) * (1 - ‖taylorCoeffZero ω 1‖ ^ 2) ∧
      ‖taylorCoeffZero ω 3‖ ≤ (1 / 3 : ℝ) *
        (1 - ‖taylorCoeffZero ω 1‖ ^ 2 -
          4 * ‖taylorCoeffZero ω 2‖ ^ 2 / (1 + ‖taylorCoeffZero ω 1‖)) := by
  obtain ⟨ω, hω_diff, hω0, hω_norm, hω_deriv, hrep⟩ :=
    (isAksentievClassU_iff_exists_omega hf.isNormalizedAnalytic).mp hf
  obtain ⟨ha3, ha4, ha5⟩ :=
    taylorCoeffZero_three_four_five_of_dslope_inv_eq hf.isNormalizedAnalytic hω_diff hω0 hrep
  obtain ⟨hc1, hc2, hc3⟩ := norm_taylorCoeffZero_one_two_three_of_norm_deriv_le hω_diff hω_deriv
  exact ⟨ω, hω_diff, hω0, hω_norm, hω_deriv, hrep, ha3, ha4, ha5, hc1, hc2, hc3⟩

end CoefficientBounds

/-! ### Second-order Hankel bounds in $\mathcal{U}$ (Lemma 2) -/

section HankelBounds

/-- Lemma 2(a): sharp bound `‖H_{2,2}(f)‖ ≤ 1` for every
`f ∈ PaperLib.Complex.IsAksentievClassU`. -/
theorem norm_taylorHankelDet_two_two_le_of_isAksentievClassU {f : ℂ → ℂ}
    (hf : IsAksentievClassU f) : ‖taylorHankelDet f 2 2‖ ≤ 1 := by
  obtain ⟨ω, -, -, -, -, -, ha3, ha4, -, -, hc2, -⟩ :=
    exists_omega_coeff_bounds_of_isAksentievClassU hf
  have ha2 := norm_taylorCoeffZero_two_le_of_isAksentievClassU hf
  rw [show taylorHankelDet f 2 2 =
      taylorCoeffZero f 2 * taylorCoeffZero ω 2 - taylorCoeffZero ω 1 ^ 2 from by
    rw [taylorHankelDet_two_two, ha3, ha4]; ring]
  calc ‖taylorCoeffZero f 2 * taylorCoeffZero ω 2 - taylorCoeffZero ω 1 ^ 2‖
      ≤ ‖taylorCoeffZero f 2 * taylorCoeffZero ω 2‖ + ‖taylorCoeffZero ω 1 ^ 2‖ :=
        norm_sub_le _ _
    _ = ‖taylorCoeffZero f 2‖ * ‖taylorCoeffZero ω 2‖ + ‖taylorCoeffZero ω 1‖ ^ 2 := by
        rw [norm_mul, norm_pow]
    _ ≤ 2 * ((1 / 2 : ℝ) * (1 - ‖taylorCoeffZero ω 1‖ ^ 2)) + ‖taylorCoeffZero ω 1‖ ^ 2 := by
        gcongr
    _ = 1 := by ring

/-- Lemma 2(c): sharp bound `‖H_{2,3}(f)‖ ≤ 1` for every `f ∈ PaperLib.Complex.IsAksentievClassU`
with `a_2 = 0`. -/
theorem norm_taylorHankelDet_two_three_le_of_two_eq_zero_of_isAksentievClassU {f : ℂ → ℂ}
    (hf : IsAksentievClassU f) (ha₂ : taylorCoeffZero f 2 = 0) :
    ‖taylorHankelDet f 2 3‖ ≤ 1 := by
  obtain ⟨ω, -, -, -, -, -, ha3, ha4, ha5, hc1, hc2, hc3⟩ :=
    exists_omega_coeff_bounds_of_isAksentievClassU hf
  let x : ℝ := ‖taylorCoeffZero ω 1‖; let y : ℝ := ‖taylorCoeffZero ω 2‖
  have hx0 : 0 ≤ x := norm_nonneg _; have hy0 : 0 ≤ y := norm_nonneg _
  have h1px : 0 < 1 + x := by linarith
  have hrew : taylorHankelDet f 2 3 =
      taylorCoeffZero ω 1 ^ 3 + taylorCoeffZero ω 1 * taylorCoeffZero ω 3 -
        taylorCoeffZero ω 2 ^ 2 := by rw [taylorHankelDet_two_three, ha3, ha4, ha5, ha₂]; ring
  have htri : ‖taylorHankelDet f 2 3‖ ≤ x ^ 3 + x * ‖taylorCoeffZero ω 3‖ + y ^ 2 := by
    rw [hrew]
    calc ‖taylorCoeffZero ω 1 ^ 3 + taylorCoeffZero ω 1 * taylorCoeffZero ω 3 -
            taylorCoeffZero ω 2 ^ 2‖
        ≤ ‖taylorCoeffZero ω 1 ^ 3 + taylorCoeffZero ω 1 * taylorCoeffZero ω 3‖ +
            ‖taylorCoeffZero ω 2 ^ 2‖ := norm_sub_le _ _
      _ ≤ (‖taylorCoeffZero ω 1 ^ 3‖ + ‖taylorCoeffZero ω 1 * taylorCoeffZero ω 3‖) +
            ‖taylorCoeffZero ω 2 ^ 2‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = x ^ 3 + x * ‖taylorCoeffZero ω 3‖ + y ^ 2 := by simp only [norm_pow, norm_mul, x, y]
  have hbound1 : x ^ 3 + x * ‖taylorCoeffZero ω 3‖ + y ^ 2 ≤
      x ^ 3 + x * (1 - x ^ 2) / 3 + ((3 - x) / (3 * (1 + x))) * y ^ 2 := by
    have h1 : x ^ 3 + x * ‖taylorCoeffZero ω 3‖ + y ^ 2 ≤
        x ^ 3 + x * ((1 / 3 : ℝ) * (1 - x ^ 2 - 4 * y ^ 2 / (1 + x))) + y ^ 2 := by gcongr
    have heq : x ^ 3 + x * ((1 / 3 : ℝ) * (1 - x ^ 2 - 4 * y ^ 2 / (1 + x))) + y ^ 2 =
        x ^ 3 + x * (1 - x ^ 2) / 3 + ((3 - x) / (3 * (1 + x))) * y ^ 2 := by
      field_simp [h1px.ne']; ring
    linarith
  have hcoeff_y : 0 ≤ (3 - x) / (3 * (1 + x)) := div_nonneg (by linarith) (by positivity)
  have hysq : y ^ 2 ≤ ((1 - x ^ 2) / 2) ^ 2 := by nlinarith
  have hbound2 : x ^ 3 + x * (1 - x ^ 2) / 3 + ((3 - x) / (3 * (1 + x))) * y ^ 2 ≤
      x ^ 3 + x * (1 - x ^ 2) / 3 + ((3 - x) / (3 * (1 + x))) * ((1 - x ^ 2) / 2) ^ 2 := by gcongr
  have hid : 1 - (x ^ 3 + x * (1 - x ^ 2) / 3 +
        ((3 - x) / (3 * (1 + x))) * ((1 - x ^ 2) / 2) ^ 2) =
      (28 * x * (1 - x) + 8 * (1 - x) ^ 3 + (1 - x) ^ 4) / 12 := by
    rw [div_pow, show (1 - x ^ 2) ^ 2 = (1 - x) ^ 2 * (1 + x) ^ 2 by ring]
    field_simp [h1px.ne']; ring
  have hpos : 0 ≤ (28 * x * (1 - x) + 8 * (1 - x) ^ 3 + (1 - x) ^ 4) / 12 := by
    have h1mx : 0 ≤ 1 - x := sub_nonneg.mpr hc1; positivity
  linarith

private lemma hankel_two_three_real_bound {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y)
    (hy_le : y ≤ (1 - x ^ 2) / 2) :
    1 - x ^ 2 + x ^ 3 + 4 * x * y - ((3 - x) / (1 + x)) * y ^ 2 ≤ 14846576 / 10000000 := by
  have h1px : 0 < 1 + x := by linarith
  have h3mx : 0 < 3 - x := by linarith
  by_cases hcase : 0 ≤ 8 * x - 3 - x ^ 2
  · let y_m : ℝ := (1 - x ^ 2) / 2
    have hdiff : (1 - x ^ 2 + x ^ 3 + 4 * x * y_m - ((3 - x) / (1 + x)) * y_m ^ 2) -
        (1 - x ^ 2 + x ^ 3 + 4 * x * y - ((3 - x) / (1 + x)) * y ^ 2) =
        (y_m - y) * ((8 * x - 3 - x ^ 2) + ((3 - x) / (1 + x)) * (y_m - y)) := by
      dsimp only [y_m]; field_simp [h1px.ne']; ring
    have hy_sub : 0 ≤ y_m - y := sub_nonneg.mpr hy_le
    have hm : 0 ≤ (y_m - y) * ((8 * x - 3 - x ^ 2) + ((3 - x) / (1 + x)) * (y_m - y)) :=
      mul_nonneg hy_sub (add_nonneg hcase (mul_nonneg (div_nonneg h3mx.le h1px.le) hy_sub))
    have hstep1 : 1 - x ^ 2 + x ^ 3 + 4 * x * y - ((3 - x) / (1 + x)) * y ^ 2 ≤
        1 - x ^ 2 + x ^ 3 + 4 * x * y_m - ((3 - x) / (1 + x)) * y_m ^ 2 := by
      linarith [hdiff, hm]
    have hstep2 : 1 - x ^ 2 + x ^ 3 + 4 * x * y_m - ((3 - x) / (1 + x)) * y_m ^ 2 =
        (1 + 12 * x - 2 * x ^ 2 - 8 * x ^ 3 + x ^ 4) / 4 := by
      dsimp only [y_m]; rw [div_pow, show (1 - x ^ 2) ^ 2 = (1 - x) ^ 2 * (1 + x) ^ 2 by ring]
      field_simp [h1px.ne']; ring
    let x₀ : ℝ := 3309 / 5000; let h : ℝ := x - x₀
    let c₀ : ℝ := (4 * (14846576 / 10000000) - 1) - 12 * x₀ + 2 * x₀ ^ 2 + 8 * x₀ ^ 3 - x₀ ^ 4
    let c₁ : ℝ := -12 + 4 * x₀ + 24 * x₀ ^ 2 - 4 * x₀ ^ 3
    let c₂ : ℝ := 2 + 24 * x₀ - 6 * x₀ ^ 2; let c₃ : ℝ := 8 - 4 * x₀
    have hpoly : 4 * (14846576 / 10000000) - (1 + 12 * x - 2 * x ^ 2 - 8 * x ^ 3 + x ^ 4) =
        (c₀ - c₁ ^ 2 / 4) + (h + c₁ / 2) ^ 2 + h ^ 2 * ((c₂ - 1) + c₃ * h - h ^ 2) := by
      dsimp only [c₀, c₁, c₂, c₃, h, x₀]; ring
    have hA : 0 ≤ c₀ - c₁ ^ 2 / 4 := by dsimp only [c₀, c₁, x₀]; norm_num
    have hquad : 0 ≤ (c₂ - 1) + c₃ * h - h ^ 2 := by
      have hm1 : -1 ≤ h := by dsimp only [h, x₀]; linarith
      have hp1 : h ≤ 1 := by dsimp only [h, x₀]; linarith
      have h12 : h ^ 2 ≤ 1 := by nlinarith
      have hc23 : (0 : ℝ) ≤ (c₂ - 1) - c₃ - 1 := by dsimp only [c₂, c₃, x₀]; norm_num
      have hc3 : 0 ≤ c₃ := by dsimp only [c₃, x₀]; norm_num
      nlinarith
    have hpos : 0 ≤ 4 * (14846576 / 10000000) - (1 + 12 * x - 2 * x ^ 2 - 8 * x ^ 3 + x ^ 4) := by
      rw [hpoly]; exact add_nonneg (add_nonneg hA (sq_nonneg _)) (mul_nonneg (sq_nonneg _) hquad)
    linarith
  · push Not at hcase
    have hx_le : x ≤ 2 / 5 := by
      nlinarith [show (x - 2 / 5) * (38 / 5 - x) = -x ^ 2 + 8 * x - 76 / 25 by ring]
    have hcomp_sq : 4 * x * y - ((3 - x) / (1 + x)) * y ^ 2 ≤ 4 * x ^ 2 * (1 + x) / (3 - x) := by
      have hid : 4 * x ^ 2 * (1 + x) / (3 - x) - (4 * x * y - ((3 - x) / (1 + x)) * y ^ 2) =
          ((3 - x) / (1 + x)) * (y - 2 * x * (1 + x) / (3 - x)) ^ 2 := by
        field_simp [h1px.ne', h3mx.ne']; ring
      have hrhs : 0 ≤ ((3 - x) / (1 + x)) * (y - 2 * x * (1 + x) / (3 - x)) ^ 2 := by positivity
      linarith
    have hnum_le : 3 - x + x ^ 2 + 8 * x ^ 3 - x ^ 4 ≤ (14846576 / 10000000) * (3 - x) := by
      have hx2 : x ^ 2 ≤ 4 / 25 := by nlinarith
      have hx3 : x ^ 3 ≤ 8 / 125 := by nlinarith
      have hx4 : 0 ≤ x ^ 4 := by positivity
      linarith
    have hfrac_le : 1 - x ^ 2 + x ^ 3 + 4 * x ^ 2 * (1 + x) / (3 - x) ≤ 14846576 / 10000000 := by
      rw [show 1 - x ^ 2 + x ^ 3 + 4 * x ^ 2 * (1 + x) / (3 - x) =
          (3 - x + x ^ 2 + 8 * x ^ 3 - x ^ 4) / (3 - x) by field_simp [h3mx.ne']; ring]
      exact (div_le_iff₀ h3mx).mpr hnum_le
    linarith

/-- Conditional form of Lemma 2(b): bound `‖H_{2,3}(f)‖ ≤ 1.4846576` for
`f ∈ PaperLib.Complex.IsAksentievClassU` under `‖taylorCoeffZero f 3‖ ≤ 3`. -/
theorem norm_taylorHankelDet_two_three_le_of_three_le_of_isAksentievClassU {f : ℂ → ℂ}
    (hf : IsAksentievClassU f) (ha₃ : ‖taylorCoeffZero f 3‖ ≤ 3) :
    ‖taylorHankelDet f 2 3‖ ≤ 14846576 / 10000000 := by
  obtain ⟨ω, -, -, -, -, -, ha3, ha4, ha5, hc1, hc2, hc3⟩ :=
    exists_omega_coeff_bounds_of_isAksentievClassU hf
  have ha₂ := norm_taylorCoeffZero_two_le_of_isAksentievClassU hf
  let x : ℝ := ‖taylorCoeffZero ω 1‖; let y : ℝ := ‖taylorCoeffZero ω 2‖
  have h1px : 0 < 1 + x := by linarith [norm_nonneg (taylorCoeffZero ω 1)]
  have hrew : taylorHankelDet f 2 3 =
      taylorCoeffZero f 3 * taylorCoeffZero ω 3 + taylorCoeffZero ω 1 ^ 3 -
        2 * taylorCoeffZero f 2 * taylorCoeffZero ω 1 * taylorCoeffZero ω 2 -
        taylorCoeffZero ω 2 ^ 2 := by rw [taylorHankelDet_two_three, ha3, ha4, ha5]; ring
  have htri : ‖taylorHankelDet f 2 3‖ ≤
      ‖taylorCoeffZero f 3‖ * ‖taylorCoeffZero ω 3‖ + x ^ 3 +
        2 * ‖taylorCoeffZero f 2‖ * x * y + y ^ 2 := by
    rw [hrew]
    calc ‖taylorCoeffZero f 3 * taylorCoeffZero ω 3 + taylorCoeffZero ω 1 ^ 3 -
            2 * taylorCoeffZero f 2 * taylorCoeffZero ω 1 * taylorCoeffZero ω 2 -
            taylorCoeffZero ω 2 ^ 2‖
        ≤ ‖taylorCoeffZero f 3 * taylorCoeffZero ω 3 + taylorCoeffZero ω 1 ^ 3 -
            2 * taylorCoeffZero f 2 * taylorCoeffZero ω 1 * taylorCoeffZero ω 2‖ +
            ‖taylorCoeffZero ω 2 ^ 2‖ := norm_sub_le _ _
      _ ≤ (‖taylorCoeffZero f 3 * taylorCoeffZero ω 3 + taylorCoeffZero ω 1 ^ 3‖ +
            ‖2 * taylorCoeffZero f 2 * taylorCoeffZero ω 1 * taylorCoeffZero ω 2‖) +
            ‖taylorCoeffZero ω 2 ^ 2‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ ((‖taylorCoeffZero f 3 * taylorCoeffZero ω 3‖ + ‖taylorCoeffZero ω 1 ^ 3‖) +
            ‖2 * taylorCoeffZero f 2 * taylorCoeffZero ω 1 * taylorCoeffZero ω 2‖) +
            ‖taylorCoeffZero ω 2 ^ 2‖ :=
          add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ = ‖taylorCoeffZero f 3‖ * ‖taylorCoeffZero ω 3‖ + x ^ 3 +
            2 * ‖taylorCoeffZero f 2‖ * x * y + y ^ 2 := by
          simp only [norm_mul, norm_pow, Complex.norm_ofNat, x, y]
  have hc3_mul := mul_le_mul ha₃ hc3 (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)
  have hxy_mul : 2 * ‖taylorCoeffZero f 2‖ * x * y ≤ 2 * 2 * x * y := by
    nlinarith [mul_nonneg (norm_nonneg (taylorCoeffZero ω 1)) (norm_nonneg (taylorCoeffZero ω 2))]
  have heq : 3 * ((1 / 3 : ℝ) * (1 - x ^ 2 - 4 * y ^ 2 / (1 + x))) + x ^ 3 + 2 * 2 * x * y +
      y ^ 2 = 1 - x ^ 2 + x ^ 3 + 4 * x * y - ((3 - x) / (1 + x)) * y ^ 2 := by
    field_simp [h1px.ne']; ring
  have hcomb : ‖taylorCoeffZero f 3‖ * ‖taylorCoeffZero ω 3‖ + x ^ 3 +
        2 * ‖taylorCoeffZero f 2‖ * x * y + y ^ 2 ≤
      1 - x ^ 2 + x ^ 3 + 4 * x * y - ((3 - x) / (1 + x)) * y ^ 2 := by linarith
  exact htri.trans (hcomb.trans (hankel_two_three_real_bound (norm_nonneg _) hc1 (norm_nonneg _)
    (by linarith)))

end HankelBounds

end Papers.arxiv_2509_09385
