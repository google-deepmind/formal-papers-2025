module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Fuchs, "The Fejér-Dirichlet Lift:
   Entire Functions and $ζ$-Factorization Identities", arXiv:2509.12297 (v1),
   https://arxiv.org/abs/2509.12297v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12297.PrimeIndicator
public import Papers.arxiv_2509_12297.FejerKernelUniform

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Three-Window Bounds, Prime Curvature, and Derivative Estimates

Formalizes the three-window partition of $(p - 1, p)$, global derivative bounds for $\phi_i$ and
$S_q$, the prime curvature $K(q, p)$ with uniform bounds $C'_{\sin}(q)$ and $C''_{\sin}(q)$
(`lem:K-bounds`, `lem:Csin-positive`), and uniform third-derivative control $T_3(q, p, \alpha)$
(`lem:third-derivative-uniform`) from `arXiv:2509.12297v1` (`fejer_kernel_lift.tex`).

## Main declarations

* `fejerMass`, `leftWindow`, `middleWindow`, `rightWindow`: Fejér mass $\Sigma(q)$ and partition.
* `rawSumReal_ge_of_mem_leftWindow` (`lem:left-only`),
  `rawSumReal_ge_of_mem_middleWindow`, `rawSumReal_gt_of_mem_middleWindow` (`lem:left-middle`).
* `abs_iteratedDeriv_phiReal_le`, `iteratedDeriv_rawSumReal_eq_tsum`,
  `contDiff_rawSumReal`, `contDiff_primeIndicatorReal`, `iteratedDeriv_primeIndicatorReal_eq`:
  global derivative bounds, smoothness, and termwise differentiation.
* `curvatureK`, `kLower`, `kUpper`, `curvatureK_bounds` (`lem:K-bounds`),
  `kLower_pos` (`lem:Csin-positive`), `sq_log_mul_rpow_neg_mul_sub_one_lt_kLower`.
* `T3`, `localThirdDerivSup`, `T3_le` (`lem:third-derivative-uniform`).

## Source correspondence (`arXiv:2509.12297v1`)

* Section 4.6 (`lem:K-bounds`) and Appendices E--F (`app:real-zero-original`,
  `app:real-zero-fsharp`, `lem:Csin-positive`, `lem:third-derivative-uniform`, `lem:left-only`,
  `lem:left-middle`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_12297

open Complex Real Finset Filter Set
open scoped Topology

/-! ### Geometric Sums, Fejér Mass, and Three-Window Bounds -/

private lemma neg_one_zpow_sq (n : ℤ) : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num

private lemma sin_add_int_mul_pi_sq (x : ℝ) (n : ℤ) :
    Real.sin (x + (n : ℝ) * π) ^ 2 = Real.sin x ^ 2 := by
  rw [Real.sin_add_int_mul_pi, mul_pow, neg_one_zpow_sq, one_mul]

private lemma cos_add_int_mul_pi_sq (x : ℝ) (n : ℤ) :
    Real.cos (x + (n : ℝ) * π) ^ 2 = Real.cos x ^ 2 := by
  rw [Real.cos_add_int_mul_pi, mul_pow, neg_one_zpow_sq, one_mul]

/-- Summability of $i \mapsto q^{-i}$ on $\mathbb{N}$ for $q > 1$. -/
theorem summable_rpow_neg_of_one_lt_real {q : ℝ} (hq : 1 < q) :
    Summable (fun i : ℕ ↦ q ^ (-(i : ℝ))) := by
  have hq0 : 0 ≤ q := by linarith
  refine (summable_geometric_of_lt_one (inv_nonneg.mpr hq0)
    (inv_lt_one_of_one_lt₀ hq)).congr fun i ↦ ?_
  rw [Real.rpow_neg hq0, Real.rpow_natCast, inv_pow]

/-- Summability of $i \mapsto \mathbf{1}_{i \ge 2} q^{-i}$ on $\mathbb{N}$ for $q > 1$. -/
theorem summable_ite_two_rpow_neg {q : ℝ} (hq : 1 < q) :
    Summable (fun i : ℕ ↦ if i < 2 then (0 : ℝ) else q ^ (-(i : ℝ))) := by
  refine Summable.of_nonneg_of_le (fun i ↦ by split_ifs <;> positivity)
    (fun i ↦ ?_) (summable_rpow_neg_of_one_lt_real hq)
  split_ifs <;> [positivity; exact le_rfl]

/-- Geometric tail sum $\sum_{i \ge 2} q^{-i} = \frac{1}{q(q - 1)}$ for $q > 1$. -/
theorem tsum_ite_two_rpow_neg {q : ℝ} (hq : 1 < q) :
    (∑' i : ℕ, if i < 2 then (0 : ℝ) else q ^ (-(i : ℝ))) = 1 / (q * (q - 1)) := by
  have hne : (q - 1) * q ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hq.ne') (by linarith)
  calc (∑' i : ℕ, if i < 2 then (0 : ℝ) else q ^ (-(i : ℝ)))
    _ = ((q - 1) * q * (∑' i : ℕ, if i < 2 then (0 : ℝ) else q ^ (-(i : ℝ)))) /
          ((q - 1) * q) := (mul_div_cancel_left₀ _ hne).symm
    _ = 1 / (q * (q - 1)) := by rw [tsum_rawWeightReal_eq_one hq]; ring

/-- Exponential decay $q^{-p} \to 0$ as $p \to \infty$ for $q > 1$. -/
theorem tendsto_rpow_neg_atTop {q : ℝ} (hq : 1 < q) :
    Tendsto (fun p : ℕ ↦ q ^ (-(p : ℝ))) atTop (𝓝 0) := by
  have hq0 : 0 ≤ q := by linarith
  have hrew : (fun p : ℕ ↦ q ^ (-(p : ℝ))) = fun p : ℕ ↦ (q⁻¹) ^ p := by
    ext p; rw [Real.rpow_neg hq0, Real.rpow_natCast, inv_pow]
  rw [hrew]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hq0) (inv_lt_one_of_one_lt₀ hq)

/-- The Fejér mass $\Sigma(q) = \sum_{i \ge 2} q^{-i} / i^2$. -/
@[expose] noncomputable def fejerMass (q : ℝ) : ℝ :=
  ∑' i : ℕ, if i < 2 then 0 else q ^ (-(i : ℝ)) / (i : ℝ) ^ 2

/-- Definitional unfolding of `fejerMass`. -/
theorem fejerMass_def (q : ℝ) :
    fejerMass q = ∑' i : ℕ, if i < 2 then 0 else q ^ (-(i : ℝ)) / (i : ℝ) ^ 2 := rfl

/-- Termwise summability of `fejerMass q` for `1 < q`. -/
theorem summable_fejerMass_term {q : ℝ} (hq : 1 < q) :
    Summable (fun i : ℕ ↦ if i < 2 then (0 : ℝ) else q ^ (-(i : ℝ)) / (i : ℝ) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun i ↦ by split_ifs <;> positivity)
    (fun i ↦ ?_) (summable_rpow_neg_of_one_lt_real hq)
  split_ifs with hi
  · positivity
  · have hi1 : (1 : ℝ) ≤ (i : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (not_lt.mp hi)
      nlinarith
    exact div_le_self (by positivity) hi1

/-- Lower bound from the $i = 2$ term: $q^{-2} / 4 \le \Sigma(q)$ for `1 < q`. -/
theorem rpow_neg_two_div_four_le_fejerMass {q : ℝ} (hq : 1 < q) :
    q ^ (-2 : ℝ) / 4 ≤ fejerMass q := by
  rw [fejerMass_def]
  have hterm : (if (2 : ℕ) < 2 then (0 : ℝ) else q ^ (-((2 : ℕ) : ℝ)) / ((2 : ℕ) : ℝ) ^ 2) =
      q ^ (-2 : ℝ) / 4 := by norm_num
  rw [← hterm]
  exact (summable_fejerMass_term hq).le_tsum 2 (fun i _ ↦ by split_ifs <;> positivity)

/-- Strict positivity $0 < \Sigma(q)$ for `1 < q`. -/
theorem fejerMass_pos {q : ℝ} (hq : 1 < q) : 0 < fejerMass q :=
  lt_of_lt_of_le (by positivity [Real.rpow_pos_of_pos (by linarith : 0 < q) (-2 : ℝ)])
    (rpow_neg_two_div_four_le_fejerMass hq)

/-- Left window $I_L(p, \alpha) = (p - 1, p - 1 + \alpha]$. -/
@[expose] def leftWindow (p : ℕ) (α : ℝ) : Set ℝ := Set.Ioc ((p : ℝ) - 1) ((p : ℝ) - 1 + α)

/-- Middle window $I_M(p, \alpha) = [p - 1 + \alpha, p - \alpha]$. -/
@[expose] def middleWindow (p : ℕ) (α : ℝ) : Set ℝ := Set.Icc ((p : ℝ) - 1 + α) ((p : ℝ) - α)

/-- Right window $I_R(p, \alpha) = [p - \alpha, p)$. -/
@[expose] def rightWindow (p : ℕ) (α : ℝ) : Set ℝ := Set.Ico ((p : ℝ) - α) (p : ℝ)

/-- Definitional unfolding of `leftWindow`. -/
theorem leftWindow_def (p : ℕ) (α : ℝ) :
    leftWindow p α = Set.Ioc ((p : ℝ) - 1) ((p : ℝ) - 1 + α) := rfl

/-- Definitional unfolding of `middleWindow`. -/
theorem middleWindow_def (p : ℕ) (α : ℝ) :
    middleWindow p α = Set.Icc ((p : ℝ) - 1 + α) ((p : ℝ) - α) := rfl

/-- Definitional unfolding of `rightWindow`. -/
theorem rightWindow_def (p : ℕ) (α : ℝ) :
    rightWindow p α = Set.Ico ((p : ℝ) - α) (p : ℝ) := rfl

/-- The three windows cover $(p - 1, p)$ for any $\alpha \in \mathbb{R}$. -/
theorem mem_windows_of_mem_Ioo {p : ℕ} {α x : ℝ} (hx : x ∈ Set.Ioo ((p : ℝ) - 1) (p : ℝ)) :
    x ∈ leftWindow p α ∨ x ∈ middleWindow p α ∨ x ∈ rightWindow p α := by
  by_cases hxL : x ≤ (p : ℝ) - 1 + α
  · exact Or.inl ⟨hx.1, hxL⟩
  · by_cases hxM : x ≤ (p : ℝ) - α
    · exact Or.inr (Or.inl ⟨le_of_not_ge hxL, hxM⟩)
    · exact Or.inr (Or.inr ⟨le_of_not_ge hxM, hx.2⟩)

/-- Left-window lower bound via the $i = 2$ harmonic (`lem:left-only`). -/
theorem rawSumReal_ge_of_mem_leftWindow {q : ℝ} (hq : 1 < q) {p : ℕ} (hp : p % 2 = 1)
    {α : ℝ} (hα : α ∈ Set.Ioc 0 (1 / 2)) {x : ℝ} (hx : x ∈ leftWindow p α) :
    q ^ (-2 : ℝ) * Real.cos (π * α / 2) ^ 2 ≤ rawSumReal q x := by
  rw [rawSumReal_def]
  have hterm : q ^ (-2 : ℝ) * phiReal x 2 ≤
      ∑' i : ℕ, if i < 2 then 0 else q ^ (-(i : ℝ)) * phiReal x i := by
    have h2 : (if (2 : ℕ) < 2 then (0 : ℝ) else q ^ (-((2 : ℕ) : ℝ)) * phiReal x 2) =
        q ^ (-2 : ℝ) * phiReal x 2 := by norm_num
    rw [← h2]
    exact (summable_rawSumReal_term hq x).le_tsum 2
      (fun i _ ↦ by split_ifs <;> positivity [phiReal_nonneg x i])
  refine le_trans ?_ hterm
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [phiReal_two_mul x (by decide : 1 ≤ 1), phiReal_one_right, one_mul]; norm_num
  obtain ⟨k, hk⟩ : ∃ k : ℕ, p = 2 * k + 1 := ⟨p / 2, by omega⟩
  let θ : ℝ := x - ((p : ℝ) - 1)
  have hθ_pos : 0 < θ := sub_pos.mpr hx.1
  have hθ_le : θ ≤ α := sub_le_iff_le_add'.mpr hx.2
  have harg : π * x / 2 = π * θ / 2 + ((k : ℤ) : ℝ) * π := by
    dsimp [θ]; rw [hk]; push_cast; ring
  rw [harg, cos_add_int_mul_pi_sq]
  have hcos_le : Real.cos (π * α / 2) ≤ Real.cos (π * θ / 2) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos, hα.2])
      (by nlinarith [Real.pi_pos, hθ_le])
  have hcos_nonneg : 0 ≤ Real.cos (π * α / 2) := Real.cos_nonneg_of_mem_Icc
    ⟨by nlinarith [Real.pi_pos, hα.1], by nlinarith [Real.pi_pos, hα.2]⟩
  exact pow_le_pow_left₀ hcos_nonneg hcos_le 2

private lemma sin_sq_ge_of_mem_middleWindow {p : ℕ} {α x : ℝ}
    (hα : α ∈ Set.Ioc 0 (1 / 2)) (hx : x ∈ middleWindow p α) :
    Real.sin (π * α) ^ 2 ≤ Real.sin (π * x) ^ 2 := by
  let u : ℝ := x - ((p : ℝ) - 1)
  have harg : π * x = π * u + (((p : ℤ) - 1 : ℤ) : ℝ) * π := by dsimp [u]; push_cast; ring
  rw [harg, sin_add_int_mul_pi_sq]
  have hsin_nonneg : 0 ≤ Real.sin (π * α) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by nlinarith [Real.pi_pos, hα.1]) (by nlinarith [Real.pi_pos, hα.2])
  have hsin_le : Real.sin (π * α) ≤ Real.sin (π * u) := by
    by_cases hu_half : u ≤ 1 / 2
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos, hα.1])
        (by nlinarith [Real.pi_pos, hu_half]) (by dsimp [u]; nlinarith [Real.pi_pos, hx.1])
    · rw [← Real.sin_pi_sub (π * u), show π - π * u = π * (1 - u) by ring]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos, hα.1])
        (by nlinarith [Real.pi_pos, hu_half]) (by dsimp [u]; nlinarith [Real.pi_pos, hx.2])
  exact pow_le_pow_left₀ hsin_nonneg hsin_le 2

/-- Strict middle-window lower bound (`lem:left-middle`): for $q > 1$, $\alpha \in (0, 1/2]$,
and $x \in I_M(p, \alpha)$, $\sin^2(\pi\alpha)\Sigma(q) < S_q(x)$. -/
theorem rawSumReal_gt_of_mem_middleWindow {q : ℝ} (hq : 1 < q) (p : ℕ)
    {α : ℝ} (hα : α ∈ Set.Ioc 0 (1 / 2)) {x : ℝ} (hx : x ∈ middleWindow p α) :
    Real.sin (π * α) ^ 2 * fejerMass q < rawSumReal q x := by
  have hsin := sin_sq_ge_of_mem_middleWindow hα hx
  have hsin_α_pos : 0 < Real.sin (π * α) := Real.sin_pos_of_pos_of_lt_pi
    (by nlinarith [Real.pi_pos, hα.1]) (by nlinarith [Real.pi_pos, hα.2])
  have hsin_half_lt : Real.sin (π * x / 2) ^ 2 < 1 := by
    refine lt_of_le_of_ne (Real.sin_sq_le_one _) fun heq ↦ ?_
    have hcos0 : Real.cos (π * x / 2) = 0 := by nlinarith [Real.cos_sq_add_sin_sq (π * x / 2)]
    rcases Real.cos_eq_zero_iff.mp hcos0 with ⟨k, hk⟩
    have hx_eq : x = ((2 * k + 1 : ℤ) : ℝ) := by
      apply mul_left_cancel₀ Real.pi_ne_zero
      calc π * x = 2 * (π * x / 2) := by ring
        _ = 2 * ((2 * (k : ℝ) + 1) * π / 2) := by rw [hk]
        _ = π * ((2 * k + 1 : ℤ) : ℝ) := by push_cast; ring
    rw [middleWindow_def, Set.mem_Icc] at hx
    have h1 : (p : ℤ) - 1 < 2 * k + 1 := (Int.cast_lt (R := ℝ)).mp (by
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_one, ← hx_eq]
      linarith [hx.1, hα.1])
    have h2 : 2 * k + 1 < (p : ℤ) := (Int.cast_lt (R := ℝ)).mp (by
      rw [Int.cast_natCast, ← hx_eq]
      linarith [hx.2, hα.1])
    omega
  have hphi2_strict : Real.sin (π * α) ^ 2 / 4 < phiReal x 2 := by
    have hid := sin_sq_mul_phiReal x (by decide : 1 ≤ 2)
    norm_num at hid
    have hphi2_pos : 0 < phiReal x 2 := by
      by_contra hle
      have h0 : phiReal x 2 = 0 := le_antisymm (not_lt.mp hle) (phiReal_nonneg x 2)
      rw [h0, mul_zero] at hid
      nlinarith [sq_pos_of_pos hsin_α_pos]
    have h4 : Real.sin (π * α) ^ 2 < 4 * phiReal x 2 :=
      calc Real.sin (π * α) ^ 2 ≤ Real.sin (π * x) ^ 2 := hsin
        _ = Real.sin (π * x / 2) ^ 2 * (4 * phiReal x 2) := by linarith [hid]
        _ < 1 * (4 * phiReal x 2) := mul_lt_mul_of_pos_right hsin_half_lt (by linarith)
        _ = 4 * phiReal x 2 := one_mul _
    linarith
  rw [fejerMass_def, rawSumReal_def, ← tsum_mul_left]
  refine Summable.tsum_lt_tsum_of_nonneg (i := 2)
    (fun i ↦ by split_ifs <;> positivity [sq_nonneg (Real.sin (π * α))]) (fun i ↦ ?_) ?_
    (summable_rawSumReal_term hq x)
  · split_ifs with hi
    · simp
    · have hi1 : 1 ≤ i := by omega
      have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi1
      have hphi_le : Real.sin (π * α) ^ 2 / (i : ℝ) ^ 2 ≤ phiReal x i := by
        rw [div_le_iff₀ (sq_pos_of_pos hi_pos)]
        calc Real.sin (π * α) ^ 2 ≤ Real.sin (π * x) ^ 2 := hsin
          _ = (i : ℝ) ^ 2 * Real.sin (π * x / (i : ℝ)) ^ 2 * phiReal x i :=
                (sin_sq_mul_phiReal x hi1).symm
          _ ≤ (i : ℝ) ^ 2 * 1 * phiReal x i := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (Real.sin_sq_le_one _) (sq_nonneg _))
                (phiReal_nonneg x i)
          _ = phiReal x i * (i : ℝ) ^ 2 := by ring
      calc Real.sin (π * α) ^ 2 * (q ^ (-(i : ℝ)) / (i : ℝ) ^ 2)
        _ = q ^ (-(i : ℝ)) * (Real.sin (π * α) ^ 2 / (i : ℝ) ^ 2) := by ring
        _ ≤ q ^ (-(i : ℝ)) * phiReal x i := mul_le_mul_of_nonneg_left hphi_le (by positivity)
  · simp only [show ¬ (2 : ℕ) < 2 by decide, ↓reduceIte, Nat.cast_ofNat]
    have hq2_pos : 0 < q ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    calc Real.sin (π * α) ^ 2 * (q ^ (-(2 : ℝ)) / (2 : ℝ) ^ 2)
      _ = q ^ (-2 : ℝ) * (Real.sin (π * α) ^ 2 / 4) := by norm_num; ring
      _ < q ^ (-2 : ℝ) * phiReal x 2 := mul_lt_mul_of_pos_left hphi2_strict hq2_pos

/-- Middle-window lower bound (`lem:left-middle`): for $q > 1$, $\alpha \in (0, 1/2]$, and
$x \in I_M(p, \alpha)$, $\sin^2(\pi\alpha)\Sigma(q) \le S_q(x)$. -/
theorem rawSumReal_ge_of_mem_middleWindow {q : ℝ} (hq : 1 < q) (p : ℕ)
    {α : ℝ} (hα : α ∈ Set.Ioc 0 (1 / 2)) {x : ℝ} (hx : x ∈ middleWindow p α) :
    Real.sin (π * α) ^ 2 * fejerMass q ≤ rawSumReal q x :=
  (rawSumReal_gt_of_mem_middleWindow hq p hα hx).le

/-! ### Global Derivative Bounds and Termwise Differentiation of `rawSumReal` -/

private lemma two_mul_sum_Icc_sub_le_sq :
    ∀ i : ℕ, 2 * ∑ k ∈ Finset.Icc 1 (i - 1), (i - k) ≤ i ^ 2 := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · have hsum : ∑ k ∈ Finset.Icc 1 i, (i + 1 - k) =
          (∑ k ∈ Finset.Icc 1 (i - 1), (i - k)) + i := by
        have hsplit : Finset.Icc 1 i = insert i (Finset.Icc 1 (i - 1)) := by
          ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        have hcongr : ∑ k ∈ Finset.Icc 1 (i - 1), (i + 1 - k) =
            (∑ k ∈ Finset.Icc 1 (i - 1), (i - k)) + (i - 1) := by
          calc ∑ k ∈ Finset.Icc 1 (i - 1), (i + 1 - k)
            _ = ∑ k ∈ Finset.Icc 1 (i - 1), ((i - k) + 1) :=
                  Finset.sum_congr rfl fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega
            _ = (∑ k ∈ Finset.Icc 1 (i - 1), (i - k)) + ∑ _ ∈ Finset.Icc 1 (i - 1), 1 :=
                  Finset.sum_add_distrib
            _ = (∑ k ∈ Finset.Icc 1 (i - 1), (i - k)) + (i - 1) := by
                  simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]; omega
        rw [hcongr]; omega
      rw [Nat.add_sub_cancel, hsum]; nlinarith

/-- Global derivative bound $|\phi_i^{(n)}(x)| \le (2\pi)^n$ for all $n, i \in \mathbb{N}$ and
$x \in \mathbb{R}$. -/
theorem abs_iteratedDeriv_phiReal_le (n : ℕ) (x : ℝ) (i : ℕ) :
    |iteratedDeriv n (fun t ↦ phiReal t i) x| ≤ (2 * π) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [abs_phiReal_le_one]
  · rcases le_or_gt i 1 with hi1 | hi2
    · interval_cases i
      · have h0 : (fun t : ℝ ↦ phiReal t 0) = fun _ ↦ 0 := funext phiReal_zero_right
        rw [h0, iteratedDeriv_const, ite_eq_right hn.ne', abs_zero]; positivity
      · have h1 : (fun t : ℝ ↦ phiReal t 1) = fun _ ↦ 1 := funext phiReal_one_right
        rw [h1, iteratedDeriv_const, ite_eq_right hn.ne', abs_zero]; positivity
    · have hi1 : 1 ≤ i := by omega
      have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi1
      let c : ℕ → ℝ := fun k ↦ 2 * π * (k : ℝ) / (i : ℝ)
      let g : ℕ → ℝ → ℝ := fun k t ↦ ((i - k : ℕ) : ℝ) * Real.cos (c k * t)
      let A : ℝ → ℝ := fun _ ↦ 1 / (i : ℝ)
      let S : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.Icc 1 (i - 1), g k t
      let B : ℝ → ℝ := fun t ↦ (2 / (i : ℝ) ^ 2) * S t
      have hfn : (fun t ↦ phiReal t i) = A + B := by
        ext t
        change phiReal t i = 1 / (i : ℝ) + (2 / (i : ℝ) ^ 2) * ∑ k ∈ Finset.Icc 1 (i - 1), g k t
        rw [phiReal_eq_cosine_sum t hi1]
        have hc : ∑ k ∈ Finset.Icc 1 (i - 1), g k t = ∑ k ∈ Finset.Icc 1 (i - 1),
            ((i - k : ℕ) : ℝ) * Real.cos (2 * π * (k : ℝ) * t / (i : ℝ)) :=
          Finset.sum_congr rfl fun k _ ↦ by
            dsimp [g, c]
            rw [show 2 * π * (k : ℝ) / (i : ℝ) * t = 2 * π * (k : ℝ) * t / (i : ℝ) by ring]
        rw [hc]
        field_simp [hi_pos.ne']
        congr 1; congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 2; ring
      have hg_cd : ∀ k ∈ Finset.Icc 1 (i - 1), ContDiffAt ℝ n (g k) x := fun k _ ↦ by
        dsimp [g]; fun_prop
      have hS_eq : S = ∑ k ∈ Finset.Icc 1 (i - 1), g k := by
        ext t; simp [S]
      have hcdS : ContDiffAt ℝ n S x := ContDiffAt.sum fun k hk ↦ hg_cd k hk
      have hcdB : ContDiffAt ℝ n B x := contDiffAt_const.mul hcdS
      have hderiv_eq : iteratedDeriv n (fun t ↦ phiReal t i) x =
          (2 / (i : ℝ) ^ 2) * ∑ k ∈ Finset.Icc 1 (i - 1), iteratedDeriv n (g k) x := by
        rw [hfn, iteratedDeriv_add contDiffAt_const hcdB, iteratedDeriv_const, ite_eq_right hn.ne',
          zero_add]
        dsimp [B]
        rw [iteratedDeriv_const_mul_field, hS_eq, iteratedDeriv_sum hg_cd]
      rw [hderiv_eq, abs_mul, abs_of_pos (by positivity)]
      have hterm : ∀ k ∈ Finset.Icc 1 (i - 1),
          |iteratedDeriv n (g k) x| ≤ ((i - k : ℕ) : ℝ) * (2 * π) ^ n := fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        have hgk : iteratedDeriv n (g k) x =
            ((i - k : ℕ) : ℝ) * (c k ^ n * iteratedDeriv n Real.cos (c k * x)) := by
          dsimp [g]; rw [iteratedDeriv_const_mul_field,
            congrFun (iteratedDeriv_comp_const_mul (Real.contDiff_cos.of_le le_top) (c k)) x]
        rw [hgk, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_mul, abs_pow]
        have hck : |c k| ≤ 2 * π := by
          dsimp [c]; rw [abs_of_nonneg (by positivity)]
          calc 2 * π * (k : ℝ) / (i : ℝ) ≤ 2 * π * (i : ℝ) / (i : ℝ) := by
                gcongr; exact_mod_cast (by omega : k ≤ i)
            _ = 2 * π := by field_simp [hi_pos.ne']
        calc ((i - k : ℕ) : ℝ) * (|c k| ^ n * |iteratedDeriv n Real.cos (c k * x)|)
          _ ≤ ((i - k : ℕ) : ℝ) * ((2 * π) ^ n * 1) := by
                gcongr; exact Real.abs_iteratedDeriv_cos_le_one n (c k * x)
          _ = ((i - k : ℕ) : ℝ) * (2 * π) ^ n := by ring
      have hsum_bd : |∑ k ∈ Finset.Icc 1 (i - 1), iteratedDeriv n (g k) x| ≤
          ((i : ℝ) ^ 2 / 2) * (2 * π) ^ n :=
        calc |∑ k ∈ Finset.Icc 1 (i - 1), iteratedDeriv n (g k) x|
          _ ≤ ∑ k ∈ Finset.Icc 1 (i - 1), |iteratedDeriv n (g k) x| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.Icc 1 (i - 1), ((i - k : ℕ) : ℝ) * (2 * π) ^ n :=
                Finset.sum_le_sum hterm
          _ = (∑ k ∈ Finset.Icc 1 (i - 1), ((i - k : ℕ) : ℝ)) * (2 * π) ^ n :=
                (Finset.sum_mul _ _ _).symm
          _ ≤ ((i : ℝ) ^ 2 / 2) * (2 * π) ^ n := by
                gcongr
                have h2 : (2 : ℝ) * ∑ k ∈ Finset.Icc 1 (i - 1), ((i - k : ℕ) : ℝ) ≤ (i : ℝ) ^ 2 :=
                  by exact_mod_cast two_mul_sum_Icc_sub_le_sq i
                linarith
      calc (2 / (i : ℝ) ^ 2) * |∑ k ∈ Finset.Icc 1 (i - 1), iteratedDeriv n (g k) x|
        _ ≤ (2 / (i : ℝ) ^ 2) * (((i : ℝ) ^ 2 / 2) * (2 * π) ^ n) := by gcongr
        _ = (2 * π) ^ n := by field_simp [hi_pos.ne']

/-- Termwise summability of the $n$-th derivative series for `rawSumReal q` (`1 < q`). -/
theorem summable_iteratedDeriv_rawSumReal_term {q : ℝ} (hq : 1 < q) (n : ℕ) (x : ℝ) :
    Summable (fun i : ℕ ↦
      if i < 2 then 0 else q ^ (-(i : ℝ)) * iteratedDeriv n (fun t ↦ phiReal t i) x) := by
  refine Summable.of_norm_bounded ((summable_rpow_neg_of_one_lt_real hq).mul_right ((2 * π) ^ n))
    fun i ↦ ?_
  split_ifs
  · rw [norm_zero]; positivity
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact mul_le_mul_of_nonneg_left (abs_iteratedDeriv_phiReal_le n x i) (by positivity)

/-- Termwise `HasDerivAt` for the $n$-th derivative series of `rawSumReal q`. -/
theorem hasDerivAt_tsum_iteratedDeriv_rawSumReal {q : ℝ} (hq : 1 < q) (n : ℕ) (x : ℝ) :
    HasDerivAt
      (fun y ↦ ∑' i : ℕ,
        if i < 2 then 0 else q ^ (-(i : ℝ)) * iteratedDeriv n (fun t ↦ phiReal t i) y)
      (∑' i : ℕ, if i < 2 then 0 else
        q ^ (-(i : ℝ)) * iteratedDeriv (n + 1) (fun t ↦ phiReal t i) x) x := by
  let g : ℕ → ℝ → ℝ := fun i y ↦
    if i < 2 then 0 else q ^ (-(i : ℝ)) * iteratedDeriv n (fun t ↦ phiReal t i) y
  let g' : ℕ → ℝ → ℝ := fun i y ↦
    if i < 2 then 0 else q ^ (-(i : ℝ)) * iteratedDeriv (n + 1) (fun t ↦ phiReal t i) y
  let u : ℕ → ℝ := fun i ↦ if i < 2 then 0 else q ^ (-(i : ℝ)) * (2 * π) ^ (n + 1)
  have hu : Summable u := by
    refine Summable.of_nonneg_of_le (fun i ↦ by dsimp [u]; split_ifs <;> positivity)
      (fun i ↦ ?_) ((summable_rpow_neg_of_one_lt_real hq).mul_right ((2 * π) ^ (n + 1)))
    dsimp [u]; split_ifs <;> [positivity; exact le_rfl]
  have hg : ∀ i y, HasDerivAt (g i) (g' i y) y := fun i y ↦ by
    dsimp [g, g']; split_ifs
    · exact hasDerivAt_const y 0
    · have hdiff : DifferentiableAt ℝ (iteratedDeriv n (fun t ↦ phiReal t i)) y :=
        ((contDiff_phiReal i (n := (n + 1 : ℕ))).differentiable_iteratedDeriv n
          (by exact_mod_cast Nat.lt_succ_self n)).differentiableAt
      simpa [iteratedDeriv_succ] using hdiff.hasDerivAt.const_mul (q ^ (-(i : ℝ)))
  have hg' : ∀ i y, ‖g' i y‖ ≤ u i := fun i y ↦ by
    dsimp [g', u]; split_ifs
    · simp
    · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      exact mul_le_mul_of_nonneg_left (abs_iteratedDeriv_phiReal_le (n + 1) y i) (by positivity)
  exact hasDerivAt_tsum hu hg hg' (summable_iteratedDeriv_rawSumReal_term hq n x) x

/-- Termwise $n$-th derivative formula for `rawSumReal q` on $\mathbb{R}$ (`1 < q`). -/
theorem iteratedDeriv_rawSumReal_eq_tsum {q : ℝ} (hq : 1 < q) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (rawSumReal q) x = ∑' i : ℕ,
      if i < 2 then 0 else q ^ (-(i : ℝ)) * iteratedDeriv n (fun t ↦ phiReal t i) x := by
  induction n generalizing x with
  | zero => simp [rawSumReal_def]
  | succ n ih =>
    have hfun : iteratedDeriv n (rawSumReal q) = fun y ↦ ∑' i : ℕ,
        if i < 2 then 0 else q ^ (-(i : ℝ)) * iteratedDeriv n (fun t ↦ phiReal t i) y :=
      funext ih
    rw [iteratedDeriv_succ, hfun]
    exact (hasDerivAt_tsum_iteratedDeriv_rawSumReal hq n x).deriv

/-- Smoothness $C^\infty(\mathbb{R})$ of `rawSumReal q` for `1 < q`. -/
theorem contDiff_rawSumReal {q : ℝ} (hq : 1 < q) {n : ℕ∞} : ContDiff ℝ n (rawSumReal q) := by
  refine contDiff_of_differentiable_iteratedDeriv fun m _ y ↦ ?_
  have hfun : iteratedDeriv m (rawSumReal q) = fun t ↦ ∑' i : ℕ,
      if i < 2 then 0 else q ^ (-(i : ℝ)) * iteratedDeriv m (fun s ↦ phiReal s i) t :=
    funext (iteratedDeriv_rawSumReal_eq_tsum hq m)
  rw [hfun]
  exact (hasDerivAt_tsum_iteratedDeriv_rawSumReal hq m y).differentiableAt

/-- Exact $n$-th derivative of $t \mapsto q^{-t}$ for $q > 0$. -/
theorem iteratedDeriv_rpow_neg (q : ℝ) (hq : 0 < q) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ q ^ (-t)) x = (-Real.log q) ^ n * q ^ (-x) := by
  have hfn : (fun t : ℝ ↦ q ^ (-t)) = fun t ↦ Real.exp (-Real.log q * t) := by
    ext t; rw [Real.rpow_def_of_pos hq]; ring_nf
  rw [hfn, congrFun (iteratedDeriv_exp_const_mul n (-Real.log q)) x]
  congr 1; rw [Real.rpow_def_of_pos hq]; ring_nf

/-- Smoothness $C^\infty(\mathbb{R})$ of `primeIndicatorReal q` for `1 < q`. -/
theorem contDiff_primeIndicatorReal {q : ℝ} (hq : 1 < q) {n : ℕ∞} :
    ContDiff ℝ n (primeIndicatorReal q) := by
  have hq0 : 0 < q := by linarith
  have hfn : primeIndicatorReal q = fun x ↦ (q - 1) * q * (rawSumReal q x - q ^ (-x)) :=
    funext (primeIndicatorReal_def q)
  have hexp : ContDiff ℝ n (fun x : ℝ ↦ q ^ (-x)) := by
    have h : (fun x : ℝ ↦ q ^ (-x)) = fun x ↦ Real.exp (-Real.log q * x) := by
      ext x; rw [Real.rpow_def_of_pos hq0]; ring_nf
    rw [h]; exact Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  rw [hfn]; exact contDiff_const.mul ((contDiff_rawSumReal hq).sub hexp)

/-- Exact $n$-th derivative of `primeIndicatorReal q` for `1 < q`. -/
theorem iteratedDeriv_primeIndicatorReal_eq {q : ℝ} (hq : 1 < q) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (primeIndicatorReal q) x =
      (q - 1) * q * (iteratedDeriv n (rawSumReal q) x - (-Real.log q) ^ n * q ^ (-x)) := by
  have hq0 : 0 < q := by linarith
  have hfn : primeIndicatorReal q = fun t ↦ (q - 1) * q * (rawSumReal q t - q ^ (-t)) :=
    funext (primeIndicatorReal_def q)
  have hexp : ContDiffAt ℝ n (fun t : ℝ ↦ q ^ (-t)) x := by
    have h : (fun t : ℝ ↦ q ^ (-t)) = fun t ↦ Real.exp (-Real.log q * t) := by
      ext t; rw [Real.rpow_def_of_pos hq0]; ring_nf
    rw [h]; exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt
  rw [hfn, iteratedDeriv_const_mul_field]
  change (q - 1) * q * iteratedDeriv n (rawSumReal q - fun t : ℝ ↦ q ^ (-t)) x = _
  rw [iteratedDeriv_sub ((contDiff_rawSumReal hq (n := n)).contDiffAt) hexp,
    iteratedDeriv_rpow_neg q hq0 n x]

/-! ### Curvature $K(q, p)$ and Uniform Bounds (`lem:K-bounds`, `lem:Csin-positive`) -/

/-- Prime curvature coefficient $K(q, p)$. -/
@[expose] noncomputable def curvatureK (q : ℝ) (p : ℕ) : ℝ :=
  (1 / 2) * ((∑' i : ℕ, if i < 2 then 0 else
    q ^ (-(i : ℝ)) * iteratedDeriv 2 (fun x ↦ phiReal x i) (p : ℝ)) -
    q ^ (-(p : ℝ)) * (Real.log q) ^ 2)

/-- Definitional unfolding of `curvatureK`. -/
theorem curvatureK_def (q : ℝ) (p : ℕ) :
    curvatureK q p = (1 / 2) * ((∑' i : ℕ, if i < 2 then 0 else
      q ^ (-(i : ℝ)) * iteratedDeriv 2 (fun x ↦ phiReal x i) (p : ℝ)) -
      q ^ (-(p : ℝ)) * (Real.log q) ^ 2) := rfl

/-- Exact second derivative of `primeIndicatorReal q` at $p$ in terms of `curvatureK q p`. -/
theorem iteratedDeriv_two_primeIndicatorReal_eq_curvatureK {q : ℝ} (hq : 1 < q) (p : ℕ) :
    iteratedDeriv 2 (primeIndicatorReal q) (p : ℝ) = 2 * (q - 1) * q * curvatureK q p := by
  rw [iteratedDeriv_primeIndicatorReal_eq hq 2 (p : ℝ),
    iteratedDeriv_rawSumReal_eq_tsum hq 2 (p : ℝ), curvatureK_def]
  have hsq : (-Real.log q) ^ 2 = (Real.log q) ^ 2 := by ring
  rw [hsq]; ring

/-- Explicit $p$-uniform lower bound $C'_{\sin}(q)$ for $K(q, p)$. -/
@[expose] noncomputable def kLower (q : ℝ) : ℝ :=
  (1 / 2) * ((π ^ 2 / 2) * q ^ (-2 : ℝ) + (8 * π ^ 2 / 27) * q ^ (-3 : ℝ) +
    (π ^ 2 / 4) * q ^ (-4 : ℝ) - (2 * π ^ 2 / 3 + (Real.log q) ^ 2) * q ^ (-5 : ℝ))

/-- Definitional unfolding of `kLower`. -/
theorem kLower_def (q : ℝ) :
    kLower q =
      (1 / 2) * ((π ^ 2 / 2) * q ^ (-2 : ℝ) + (8 * π ^ 2 / 27) * q ^ (-3 : ℝ) +
        (π ^ 2 / 4) * q ^ (-4 : ℝ) - (2 * π ^ 2 / 3 + (Real.log q) ^ 2) * q ^ (-5 : ℝ)) := rfl

/-- Explicit $p$-uniform upper bound $C''_{\sin}(q)$ for $K(q, p)$. -/
@[expose] noncomputable def kUpper (q : ℝ) : ℝ :=
  (1 / 2) * ((π ^ 2 / 2) * q ^ (-2 : ℝ) + (8 * π ^ 2 / 27) * q ^ (-3 : ℝ) +
    (π ^ 2 / 4) * q ^ (-4 : ℝ) + (π ^ 2 / 2) * q ^ (-5 : ℝ) + (π ^ 2 / 2) * q ^ (-6 : ℝ)) +
    (π ^ 2 / 4) * (q ^ (-7 : ℝ) / (1 - 1 / q))

/-- Definitional unfolding of `kUpper`. -/
theorem kUpper_def (q : ℝ) :
    kUpper q =
      (1 / 2) * ((π ^ 2 / 2) * q ^ (-2 : ℝ) + (8 * π ^ 2 / 27) * q ^ (-3 : ℝ) +
        (π ^ 2 / 4) * q ^ (-4 : ℝ) + (π ^ 2 / 2) * q ^ (-5 : ℝ) + (π ^ 2 / 2) * q ^ (-6 : ℝ)) +
        (π ^ 2 / 4) * (q ^ (-7 : ℝ) / (1 - 1 / q)) := rfl

/-- Exact values of $\phi_i''(p)$ at $i = 2, 3, 4$ for odd primes $p \ge 5$. -/
theorem iteratedDeriv_two_phiReal_two_three_four {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    iteratedDeriv 2 (fun x ↦ phiReal x 2) (p : ℝ) = π ^ 2 / 2 ∧
      iteratedDeriv 2 (fun x ↦ phiReal x 3) (p : ℝ) = 8 * π ^ 2 / 27 ∧
      iteratedDeriv 2 (fun x ↦ phiReal x 4) (p : ℝ) = π ^ 2 / 4 := by
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hnd2 : ¬ ((2 : ℤ) ∣ (p : ℤ)) := fun h ↦ by have := Int.ofNat_dvd.mp h; omega
  have hnd3 : ¬ ((3 : ℤ) ∣ (p : ℤ)) := fun h ↦ by
    rcases hp.eq_one_or_self_of_dvd 3 (Int.ofNat_dvd.mp h) with h1 | h3 <;> omega
  have hnd4 : ¬ ((4 : ℤ) ∣ (p : ℤ)) := fun h ↦ by have := Int.ofNat_dvd.mp h; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [show (p : ℝ) = ((p : ℤ) : ℝ) by rfl, iteratedDeriv_two_phiReal_of_not_dvd (by decide) hnd2]
    obtain ⟨k, hk⟩ : ∃ k : ℕ, p = 2 * k + 1 := ⟨p / 2, by omega⟩
    have hsin : Real.sin (π * ((p : ℤ) : ℝ) / (2 : ℕ)) ^ 2 = 1 := by
      have harg : π * ((p : ℤ) : ℝ) / (2 : ℕ) = π / 2 + ((k : ℤ) : ℝ) * π := by
        rw [hk]; push_cast; ring
      rw [harg, sin_add_int_mul_pi_sq, Real.sin_pi_div_two, one_pow]
    rw [hsin]; norm_num; ring
  · rw [show (p : ℝ) = ((p : ℤ) : ℝ) by rfl, iteratedDeriv_two_phiReal_of_not_dvd (by decide) hnd3]
    have hsin : Real.sin (π * ((p : ℤ) : ℝ) / (3 : ℕ)) ^ 2 = 3 / 4 := by
      let k : ℕ := p / 3
      rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with hr | hr
      · have harg : π * ((p : ℤ) : ℝ) / (3 : ℕ) = π / 3 + ((k : ℤ) : ℝ) * π := by
          have hk : p = 3 * k + 1 := by omega
          rw [hk]; push_cast; ring
        rw [harg, sin_add_int_mul_pi_sq, Real.sq_sin_pi_div_three]
      · have harg : π * ((p : ℤ) : ℝ) / (3 : ℕ) = (π - π / 3) + ((k : ℤ) : ℝ) * π := by
          have hk : p = 3 * k + 2 := by omega
          rw [hk]; push_cast; ring
        rw [harg, sin_add_int_mul_pi_sq, Real.sin_pi_sub, Real.sq_sin_pi_div_three]
    rw [hsin]; norm_num; ring
  · rw [show (p : ℝ) = ((p : ℤ) : ℝ) by rfl, iteratedDeriv_two_phiReal_of_not_dvd (by decide) hnd4]
    have hsin : Real.sin (π * ((p : ℤ) : ℝ) / (4 : ℕ)) ^ 2 = 1 / 2 := by
      let k : ℕ := p / 4
      rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with hr | hr
      · have harg : π * ((p : ℤ) : ℝ) / (4 : ℕ) = π / 4 + ((k : ℤ) : ℝ) * π := by
          have hk : p = 4 * k + 1 := by omega
          rw [hk]; push_cast; ring
        rw [harg, sin_add_int_mul_pi_sq, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      · have harg : π * ((p : ℤ) : ℝ) / (4 : ℕ) = (π - π / 4) + ((k : ℤ) : ℝ) * π := by
          have hk : p = 4 * k + 3 := by omega
          rw [hk]; push_cast; ring
        rw [harg, sin_add_int_mul_pi_sq, Real.sin_pi_sub, Real.sin_pi_div_four, div_pow,
          Real.sq_sqrt (by norm_num)]
        norm_num
    rw [hsin]; norm_num; ring

/-- Comparison bound for the prime-divisor $q^{-p}$ remainder term against $q^{-5}$ (`p ≥ 5`). -/
theorem neg_rpow_five_rem_le {q : ℝ} (hq : 1 < q) {p : ℕ} (hp5 : 5 ≤ p) :
    -(2 * π ^ 2 / 3 + (Real.log q) ^ 2) * q ^ (-5 : ℝ) ≤
      -(2 * π ^ 2 / 3) * q ^ (-(p : ℝ)) - q ^ (-(p : ℝ)) * (Real.log q) ^ 2 := by
  have hqp : q ^ (-(p : ℝ)) ≤ q ^ (-5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hq.le
      (by simp only [neg_le_neg_iff, Nat.ofNat_le_cast]; exact hp5)
  have hc : 0 ≤ 2 * π ^ 2 / 3 + (Real.log q) ^ 2 := by positivity
  calc -(2 * π ^ 2 / 3 + (Real.log q) ^ 2) * q ^ (-5 : ℝ)
    _ ≤ -(2 * π ^ 2 / 3 + (Real.log q) ^ 2) * q ^ (-(p : ℝ)) := by nlinarith
    _ = -(2 * π ^ 2 / 3) * q ^ (-(p : ℝ)) - q ^ (-(p : ℝ)) * (Real.log q) ^ 2 := by ring

/-- Uniform curvature bounds $C'_{\sin}(q) \le K(q, p) \le C''_{\sin}(q)$ (`lem:K-bounds`)
for every $q > 1$ and odd prime $p \ge 5$. -/
theorem curvatureK_bounds {q : ℝ} (hq : 1 < q) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    kLower q ≤ curvatureK q p ∧ curvatureK q p ≤ kUpper q := by
  have hq0 : 0 < q := by linarith
  obtain ⟨h2v, h3v, h4v⟩ := iteratedDeriv_two_phiReal_two_three_four hp hp5
  let f : ℕ → ℝ := fun i ↦
    if i < 2 then 0 else q ^ (-(i : ℝ)) * iteratedDeriv 2 (fun x ↦ phiReal x i) (p : ℝ)
  have hf_sum : Summable f := summable_iteratedDeriv_rawSumReal_term hq 2 (p : ℝ)
  have hf2 : f 2 = (π ^ 2 / 2) * q ^ (-2 : ℝ) := by dsimp [f]; rw [h2v]; norm_num; ring
  have hf3 : f 3 = (8 * π ^ 2 / 27) * q ^ (-3 : ℝ) := by dsimp [f]; rw [h3v]; norm_num; ring
  have hf4 : f 4 = (π ^ 2 / 4) * q ^ (-4 : ℝ) := by dsimp [f]; rw [h4v]; norm_num; ring
  have hnot_dvd_ne : ∀ i : ℕ, 2 ≤ i → i ≠ p → ¬ ((i : ℤ) ∣ (p : ℤ)) := fun i hi hne h ↦ by
    rcases hp.eq_one_or_self_of_dvd i (Int.ofNat_dvd.mp h) with h1 | hp_eq <;> omega
  have hle_half : ∀ i : ℕ, 2 ≤ i →
      iteratedDeriv 2 (fun x ↦ phiReal x i) (p : ℝ) ≤ π ^ 2 / 2 := fun i hi ↦ by
    by_cases hne : i = p
    · subst hne
      have hneg := (iteratedDeriv_two_phiReal_neg_of_dvd hi (dvd_refl (i : ℤ))).2
      norm_cast at hneg; linarith [sq_nonneg π]
    · exact iteratedDeriv_two_phiReal_le_of_not_dvd hi (hnot_dvd_ne i hi hne)
  have h_lower : kLower q ≤ curvatureK q p := by
    rw [kLower_def, curvatureK_def]
    change _ ≤ (1 / 2) * ((∑' i, f i) - q ^ (-(p : ℝ)) * (Real.log q) ^ 2)
    rw [← hf_sum.sum_add_tsum_nat_add 5]
    have hhead : ∑ i ∈ Finset.range 5, f i =
        (π ^ 2 / 2) * q ^ (-2 : ℝ) + (8 * π ^ 2 / 27) * q ^ (-3 : ℝ) +
          (π ^ 2 / 4) * q ^ (-4 : ℝ) := by
      have hf0 : f 0 = 0 := by simp [f]
      have hf1 : f 1 = 0 := by simp [f]
      simp [Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4, add_assoc]
    let g : ℕ → ℝ := fun j ↦ if j + 5 = p then -(2 * π ^ 2 / 3) * q ^ (-(p : ℝ)) else 0
    have hg_sum : Summable g := summable_of_ne_finset_zero (s := {p - 5}) fun j hj ↦ by
      simp only [Finset.mem_singleton] at hj; dsimp [g]; rw [ite_eq_right (by omega)]
    have hg_tsum : ∑' j : ℕ, g j = -(2 * π ^ 2 / 3) * q ^ (-(p : ℝ)) := by
      rw [tsum_eq_single (p - 5) (fun j hj ↦ by dsimp [g]; rw [ite_eq_right (by omega)])]
      dsimp [g]; rw [ite_eq_left (by omega)]
    have htail_le : -(2 * π ^ 2 / 3) * q ^ (-(p : ℝ)) ≤ ∑' j : ℕ, f (j + 5) := by
      rw [← hg_tsum]
      refine hg_sum.tsum_le_tsum (fun j ↦ ?_) ((summable_nat_add_iff 5).mpr hf_sum)
      change (if j + 5 = p then -(2 * π ^ 2 / 3) * q ^ (-(p : ℝ)) else 0) ≤
        (if j + 5 < 2 then 0 else q ^ (-((j + 5 : ℕ) : ℝ)) *
          iteratedDeriv 2 (fun x ↦ phiReal x (j + 5)) (p : ℝ))
      split_ifs with hjp hj2
      · omega
      · subst hjp
        rw [mul_comm (-(2 * π ^ 2 / 3))]
        exact mul_le_mul_of_nonneg_left
          (iteratedDeriv_two_phiReal_neg_of_dvd (by omega : 2 ≤ j + 5) (dvd_refl _)).1
          (Real.rpow_nonneg hq0.le _)
      · exact le_rfl
      · exact mul_nonneg (by positivity)
          (iteratedDeriv_two_phiReal_pos_of_not_dvd (by omega : 1 ≤ j + 5)
            (hnot_dvd_ne (j + 5) (by omega) hjp)).le
    rw [hhead]; linarith [neg_rpow_five_rem_le hq hp5]
  have h_upper : curvatureK q p ≤ kUpper q := by
    rw [curvatureK_def, kUpper_def]
    change (1 / 2) * ((∑' i, f i) - q ^ (-(p : ℝ)) * (Real.log q) ^ 2) ≤ _
    rw [← hf_sum.sum_add_tsum_nat_add 7]
    have hhead7 : ∑ i ∈ Finset.range 7, f i ≤
        (π ^ 2 / 2) * q ^ (-2 : ℝ) + (8 * π ^ 2 / 27) * q ^ (-3 : ℝ) +
          (π ^ 2 / 4) * q ^ (-4 : ℝ) + (π ^ 2 / 2) * q ^ (-5 : ℝ) +
          (π ^ 2 / 2) * q ^ (-6 : ℝ) := by
      have hf0 : f 0 = 0 := by simp [f]
      have hf1 : f 1 = 0 := by simp [f]
      have hf5 : f 5 ≤ (π ^ 2 / 2) * q ^ (-5 : ℝ) := by
        dsimp [f]; norm_num; rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hle_half 5 (by decide)) (by positivity)
      have hf6 : f 6 ≤ (π ^ 2 / 2) * q ^ (-6 : ℝ) := by
        dsimp [f]; norm_num; rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hle_half 6 (by decide)) (by positivity)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      rw [hf0, hf1, hf2, hf3, hf4]; linarith
    have htail_sum : Summable (fun j : ℕ ↦ (π ^ 2 / 2) * q ^ (-((j + 7 : ℕ) : ℝ))) :=
      ((summable_nat_add_iff 7).mpr (summable_rpow_neg_of_one_lt_real hq)).mul_left _
    have htail_ge : ∑' j : ℕ, f (j + 7) ≤ (π ^ 2 / 2) * (q ^ (-7 : ℝ) / (1 - 1 / q)) := by
      have hgeom : (∑' j : ℕ, (π ^ 2 / 2) * q ^ (-((j + 7 : ℕ) : ℝ))) =
          (π ^ 2 / 2) * (q ^ (-7 : ℝ) / (1 - 1 / q)) := by
        have hrew : (fun j : ℕ ↦ (π ^ 2 / 2) * q ^ (-((j + 7 : ℕ) : ℝ))) =
            fun j : ℕ ↦ ((π ^ 2 / 2) * q ^ (-7 : ℝ)) * (q⁻¹) ^ j := by
          ext j; rw [Nat.cast_add, neg_add, Real.rpow_add hq0, Real.rpow_neg hq0.le,
            Real.rpow_natCast, inv_pow]; norm_num; ring
        rw [hrew, tsum_mul_left,
          tsum_geometric_of_lt_one (inv_nonneg.mpr hq0.le) (inv_lt_one_of_one_lt₀ hq),
          div_eq_mul_inv, one_div]; ring
      rw [← hgeom]
      refine ((summable_nat_add_iff 7).mpr hf_sum).tsum_le_tsum (fun j ↦ ?_) htail_sum
      change (if j + 7 < 2 then 0 else q ^ (-((j + 7 : ℕ) : ℝ)) *
        iteratedDeriv 2 (fun x ↦ phiReal x (j + 7)) (p : ℝ)) ≤
          (π ^ 2 / 2) * q ^ (-((j + 7 : ℕ) : ℝ))
      split_ifs with hj2
      · omega
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hle_half (j + 7) (by omega)) (by positivity)
    have hlog_nonneg : 0 ≤ q ^ (-(p : ℝ)) * (Real.log q) ^ 2 := by positivity
    linarith
  exact ⟨h_lower, h_upper⟩

private lemma two_mul_rpow_five_mul_kLower {q : ℝ} (hq : 0 < q) :
    2 * q ^ 5 * kLower q =
      π ^ 2 * ((1 / 2 : ℝ) * q ^ 3 + (8 / 27 : ℝ) * q ^ 2 + (1 / 4 : ℝ) * q - 2 / 3) -
        (Real.log q) ^ 2 := by
  rw [kLower_def]
  have hpow : ∀ k : ℕ, k ≤ 5 → q ^ (-(k : ℝ)) * q ^ (5 : ℕ) = q ^ ((5 - k : ℕ) : ℝ) :=
    fun k hk ↦ by
      rw [← Real.rpow_natCast q 5, ← Real.rpow_add hq]
      congr 1; rw [Nat.cast_sub hk]; ring
  have h2 : q ^ (-2 : ℝ) * q ^ 5 = q ^ 3 := by simpa using hpow 2 (by decide)
  have h3 : q ^ (-3 : ℝ) * q ^ 5 = q ^ 2 := by simpa using hpow 3 (by decide)
  have h4 : q ^ (-4 : ℝ) * q ^ 5 = q := by simpa using hpow 4 (by decide)
  have h5 : q ^ (-5 : ℝ) * q ^ 5 = 1 := by simpa using hpow 5 (by decide)
  linear_combination (π ^ 2 / 2) * h2 + (8 * π ^ 2 / 27) * h3 + (π ^ 2 / 4) * h4 -
    (2 * π ^ 2 / 3 + (Real.log q) ^ 2) * h5

/-- Strict positivity $0 < C'_{\sin}(q)$ for all $q > 1$ (`lem:Csin-positive`). -/
theorem kLower_pos {q : ℝ} (hq : 1 < q) : 0 < kLower q := by
  have hq0 : 0 < q := by linarith
  let t : ℝ := q - 1
  have ht : 0 < t := sub_pos.mpr hq
  have hqt : q = 1 + t := by dsimp [t]; ring
  have hlog_sq : (Real.log q) ^ 2 ≤ t ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos hq0
    have h2 : 0 ≤ Real.log q := (Real.log_pos hq).le
    nlinarith
  have hpi2 : 9 < π ^ 2 := by nlinarith [Real.pi_gt_three]
  have hpoly_pos : 0 < (1 / 2 : ℝ) * q ^ 3 + (8 / 27 : ℝ) * q ^ 2 + (1 / 4 : ℝ) * q - 2 / 3 := by
    rw [hqt]; nlinarith
  have h1 : 9 * ((1 / 2 : ℝ) * q ^ 3 + (8 / 27 : ℝ) * q ^ 2 + (1 / 4 : ℝ) * q - 2 / 3) <
      π ^ 2 * ((1 / 2 : ℝ) * q ^ 3 + (8 / 27 : ℝ) * q ^ 2 + (1 / 4 : ℝ) * q - 2 / 3) :=
    mul_lt_mul_of_pos_right hpi2 hpoly_pos
  have h2 : t ^ 2 < 9 * ((1 / 2 : ℝ) * (1 + t) ^ 3 + (8 / 27 : ℝ) * (1 + t) ^ 2 +
      (1 / 4 : ℝ) * (1 + t) - 2 / 3) := by nlinarith
  rw [← hqt] at h2
  have hprod_pos : 0 < 2 * q ^ 5 * kLower q := by
    rw [two_mul_rpow_five_mul_kLower hq0]; linarith
  exact pos_of_mul_pos_right hprod_pos (by positivity)

/-- Strict positivity $0 < K(q, p)$ for all $q > 1$ and odd primes $p \ge 5$. -/
theorem curvatureK_pos {q : ℝ} (hq : 1 < q) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    0 < curvatureK q p :=
  lt_of_lt_of_le (kLower_pos hq) (curvatureK_bounds hq hp hp5).1

/-- Ordering $C'_{\sin}(q) \le C''_{\sin}(q)$ for all $q > 1$. -/
theorem kLower_le_kUpper {q : ℝ} (hq : 1 < q) : kLower q ≤ kUpper q := by
  have hb := curvatureK_bounds hq (by decide : Nat.Prime 5) (le_refl 5)
  exact hb.1.trans hb.2

/-- Global right-window curvature dominance:
$(\log q)^2 q^{-p} (q^\alpha - 1) < C'_{\sin}(q)$ for $q > 1$, $p \ge 5$, $\alpha \in (0, 1/2)$. -/
theorem sq_log_mul_rpow_neg_mul_sub_one_lt_kLower {q : ℝ} (hq : 1 < q) {p : ℕ} (hp5 : 5 ≤ p)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 (1 / 2)) :
    (Real.log q) ^ 2 * q ^ (-(p : ℝ)) * (q ^ α - 1) < kLower q := by
  have hq0 : 0 < q := by linarith
  let u : ℝ := Real.sqrt q
  have hu_gt : 1 < u := Real.lt_sqrt_of_sq_lt (by simpa using hq)
  let t : ℝ := u - 1
  have ht : 0 < t := sub_pos.mpr hu_gt
  have hut : u = 1 + t := by dsimp [t]; ring
  have hqu : q = u ^ 2 := (Real.sq_sqrt hq0.le).symm
  have hlog_sq : (Real.log q) ^ 2 ≤ 4 * t ^ 2 := by
    have hlog_le : Real.log q ≤ 2 * t := by
      rw [hqu, Real.log_pow]; norm_num
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < u)]
    have hlog0 : 0 ≤ Real.log q := (Real.log_pos hq).le
    nlinarith
  have hq_alpha : q ^ α - 1 < t := by
    have hlt := Real.rpow_lt_rpow_of_exponent_lt hq hα.2
    rw [← Real.sqrt_eq_rpow] at hlt; dsimp [t, u]; linarith
  have hqp : q ^ (-(p : ℝ)) ≤ q ^ (-5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hq.le
      (by simp only [neg_le_neg_iff, Nat.ofNat_le_cast]; exact hp5)
  have hqα_pos : 0 < q ^ α - 1 := sub_pos.mpr (Real.one_lt_rpow hq hα.1)
  have hlog_pos : 0 < Real.log q := Real.log_pos hq
  have hterm_lt : (Real.log q) ^ 2 * q ^ (-(p : ℝ)) * (q ^ α - 1) <
      (Real.log q) ^ 2 * q ^ (-5 : ℝ) * t :=
    calc (Real.log q) ^ 2 * q ^ (-(p : ℝ)) * (q ^ α - 1)
      _ ≤ (Real.log q) ^ 2 * q ^ (-5 : ℝ) * (q ^ α - 1) := by gcongr
      _ < (Real.log q) ^ 2 * q ^ (-5 : ℝ) * t := mul_lt_mul_of_pos_left hq_alpha (by positivity)
  have hpi2 : 9 < π ^ 2 := by nlinarith [Real.pi_gt_three]
  have hpoly_pos : 0 < (1 / 2 : ℝ) * q ^ 3 + (8 / 27 : ℝ) * q ^ 2 + (1 / 4 : ℝ) * q - 2 / 3 := by
    rw [hqu, hut]; nlinarith
  have hdiff_pos : 0 < π ^ 2 *
      ((1 / 2 : ℝ) * q ^ 3 + (8 / 27 : ℝ) * q ^ 2 + (1 / 4 : ℝ) * q - 2 / 3) -
        (Real.log q) ^ 2 * (1 + 2 * t) := by
    have h1 : 9 * ((1 / 2 : ℝ) * q ^ 3 + (8 / 27 : ℝ) * q ^ 2 + (1 / 4 : ℝ) * q - 2 / 3) <
        π ^ 2 * ((1 / 2 : ℝ) * q ^ 3 + (8 / 27 : ℝ) * q ^ 2 + (1 / 4 : ℝ) * q - 2 / 3) :=
      mul_lt_mul_of_pos_right hpi2 hpoly_pos
    have hpoly_u : 4 * t ^ 2 * (1 + 2 * t) <
        9 * ((1 / 2 : ℝ) * (1 + t) ^ 6 + (8 / 27 : ℝ) * (1 + t) ^ 4 +
          (1 / 4 : ℝ) * (1 + t) ^ 2 - 2 / 3) := by
      have hcalc : 9 * ((1 / 2 : ℝ) * (1 + t) ^ 6 + (8 / 27 : ℝ) * (1 + t) ^ 4 +
          (1 / 4 : ℝ) * (1 + t) ^ 2 - 2 / 3) - 4 * t ^ 2 * (1 + 2 * t) =
          41 / 12 + (253 / 6) * t + (327 / 4) * t ^ 2 + (278 / 3) * t ^ 3 +
            (421 / 6) * t ^ 4 + 27 * t ^ 5 + (9 / 2) * t ^ 6 := by ring
      have hpos : 0 < 41 / 12 + (253 / 6) * t + (327 / 4) * t ^ 2 + (278 / 3) * t ^ 3 +
          (421 / 6) * t ^ 4 + 27 * t ^ 5 + (9 / 2) * t ^ 6 := by positivity
      linarith
    have h3 : (Real.log q) ^ 2 * (1 + 2 * t) ≤ 4 * t ^ 2 * (1 + 2 * t) := by gcongr
    have hq_poly : (1 + t) ^ 6 = q ^ 3 ∧ (1 + t) ^ 4 = q ^ 2 ∧ (1 + t) ^ 2 = q := by
      rw [hqu, hut]; exact ⟨by ring, by ring, by ring⟩
    rw [hq_poly.1, hq_poly.2.1, hq_poly.2.2] at hpoly_u
    linarith
  have hq5_cancel : q ^ (-5 : ℝ) * q ^ 5 = 1 := by
    rw [← Real.rpow_natCast q 5, ← Real.rpow_add hq0]; norm_num
  have hmul_pos : 0 < 2 * q ^ 5 * (kLower q - (Real.log q) ^ 2 * q ^ (-5 : ℝ) * t) :=
    calc 2 * q ^ 5 * (kLower q - (Real.log q) ^ 2 * q ^ (-5 : ℝ) * t)
      _ = 2 * q ^ 5 * kLower q - 2 * (Real.log q) ^ 2 * (q ^ (-5 : ℝ) * q ^ 5) * t := by ring
      _ = π ^ 2 * ((1 / 2 : ℝ) * q ^ 3 + (8 / 27 : ℝ) * q ^ 2 + (1 / 4 : ℝ) * q - 2 / 3) -
            (Real.log q) ^ 2 * (1 + 2 * t) := by
            rw [two_mul_rpow_five_mul_kLower hq0, hq5_cancel]; ring
      _ > 0 := hdiff_pos
  have hlt_K : (Real.log q) ^ 2 * q ^ (-5 : ℝ) * t < kLower q := by
    linarith [pos_of_mul_pos_right hmul_pos (by positivity)]
  exact hterm_lt.trans hlt_K

/-! ### Uniform Third-Derivative Control (`T3`, `lem:third-derivative-uniform`) -/

/-- Uniform third-derivative supremum
$T_3(q, p, \alpha) = \sup_{|x - p| \le \alpha} \sum_{i \ge 2} q^{-i} |\phi_i^{(3)}(x)|$. -/
@[expose] noncomputable def T3 (q : ℝ) (p : ℕ) (α : ℝ) : ℝ :=
  ⨆ x ∈ Set.Icc ((p : ℝ) - α) ((p : ℝ) + α),
    ∑' i : ℕ, if i < 2 then 0 else q ^ (-(i : ℝ)) * |iteratedDeriv 3 (fun t ↦ phiReal t i) x|

/-- Definitional unfolding of `T3`. -/
theorem T3_def (q : ℝ) (p : ℕ) (α : ℝ) :
    T3 q p α =
      ⨆ x ∈ Set.Icc ((p : ℝ) - α) ((p : ℝ) + α),
        ∑' i : ℕ,
          if i < 2 then 0 else q ^ (-(i : ℝ)) * |iteratedDeriv 3 (fun t ↦ phiReal t i) x| := rfl

/-- Local third-derivative supremum $C_{\mathrm{loc}}(p, \alpha) = \sup_{|x - p| \le \alpha}
|\phi_p^{(3)}(x)|$. -/
@[expose] noncomputable def localThirdDerivSup (p : ℕ) (α : ℝ) : ℝ :=
  ⨆ x ∈ Set.Icc ((p : ℝ) - α) ((p : ℝ) + α), |iteratedDeriv 3 (fun t ↦ phiReal t p) x|

/-- Definitional unfolding of `localThirdDerivSup`. -/
theorem localThirdDerivSup_def (p : ℕ) (α : ℝ) :
    localThirdDerivSup p α =
      ⨆ x ∈ Set.Icc ((p : ℝ) - α) ((p : ℝ) + α),
        |iteratedDeriv 3 (fun t ↦ phiReal t p) x| := rfl

private lemma le_biSup_Icc {f : ℝ → ℝ} {p : ℕ} {α M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ y ∈ Set.Icc ((p : ℝ) - α) ((p : ℝ) + α), f y ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc ((p : ℝ) - α) ((p : ℝ) + α)) :
    f x ≤ ⨆ y ∈ Set.Icc ((p : ℝ) - α) ((p : ℝ) + α), f y := by
  have hbd : BddAbove (Set.range fun y : ℝ ↦
      ⨆ (_ : y ∈ Set.Icc ((p : ℝ) - α) ((p : ℝ) + α)), f y) :=
    ⟨M, Set.forall_mem_range.mpr fun y ↦ Real.iSup_le (hb y) hM⟩
  have hbd_x : BddAbove (Set.range fun _ : x ∈ Set.Icc ((p : ℝ) - α) ((p : ℝ) + α) ↦ f x) :=
    Set.Finite.bddAbove (Set.finite_range _)
  exact le_trans (le_ciSup hbd_x hx) (le_ciSup hbd x)

/-- Global bound $C_{\mathrm{loc}}(p, \alpha) \le 8 \pi^3$. -/
theorem localThirdDerivSup_le (p : ℕ) (α : ℝ) : localThirdDerivSup p α ≤ 8 * π ^ 3 := by
  rw [localThirdDerivSup_def]
  have h8 : (0 : ℝ) ≤ 8 * π ^ 3 := by positivity
  refine Real.iSup_le (fun x ↦ Real.iSup_le (fun _ ↦ ?_) h8) h8
  exact (abs_iteratedDeriv_phiReal_le 3 x p).trans_eq (by ring)

/-- Summability of the weighted $|\phi_i^{(3)}(x)|$ series for $q > 1$. -/
theorem summable_T3_term {q : ℝ} (hq : 1 < q) (x : ℝ) :
    Summable (fun i : ℕ ↦
      if i < 2 then (0 : ℝ) else q ^ (-(i : ℝ)) * |iteratedDeriv 3 (fun t ↦ phiReal t i) x|) := by
  refine Summable.of_nonneg_of_le (fun i ↦ by split_ifs <;> positivity)
    (fun i ↦ ?_) ((summable_rpow_neg_of_one_lt_real hq).mul_right ((2 * π) ^ 3))
  split_ifs <;> [positivity; exact mul_le_mul_of_nonneg_left
    (abs_iteratedDeriv_phiReal_le 3 x i) (by positivity)]

/-- Global third-derivative series bound $\sum_{i \ge 2} q^{-i} |\phi_i^{(3)}(x)| \le
\frac{8\pi^3}{q(q - 1)}$ for $q > 1$. -/
theorem tsum_T3_term_le {q : ℝ} (hq : 1 < q) (x : ℝ) :
    (∑' i : ℕ, if i < 2 then 0 else q ^ (-(i : ℝ)) * |iteratedDeriv 3 (fun t ↦ phiReal t i) x|) ≤
      (8 * π ^ 3) * (1 / (q * (q - 1))) := by
  rw [← tsum_ite_two_rpow_neg hq, ← tsum_mul_left]
  refine (summable_T3_term hq x).tsum_le_tsum (fun i ↦ ?_)
    ((summable_ite_two_rpow_neg hq).mul_left _)
  split_ifs
  · simp
  · calc q ^ (-(i : ℝ)) * |iteratedDeriv 3 (fun t ↦ phiReal t i) x|
      _ ≤ q ^ (-(i : ℝ)) * (8 * π ^ 3) :=
            mul_le_mul_of_nonneg_left
              ((abs_iteratedDeriv_phiReal_le 3 x i).trans_eq (by ring)) (by positivity)
      _ = (8 * π ^ 3) * q ^ (-(i : ℝ)) := by ring

/-- Nonnegativity $0 \le T_3(q, p, \alpha)$ when $0 \le \alpha$. -/
theorem T3_nonneg {q : ℝ} (hq : 1 < q) (p : ℕ) {α : ℝ} (hα : 0 ≤ α) : 0 ≤ T3 q p α := by
  rw [T3_def]
  have hp_mem : (p : ℝ) ∈ Set.Icc ((p : ℝ) - α) ((p : ℝ) + α) := ⟨by linarith, by linarith⟩
  have hM : 0 ≤ (8 * π ^ 3) * (1 / (q * (q - 1))) := by positivity [sub_nonneg.mpr hq.le]
  have h0 : (0 : ℝ) ≤ ∑' i : ℕ, if i < 2 then 0 else
      q ^ (-(i : ℝ)) * |iteratedDeriv 3 (fun t ↦ phiReal t i) (p : ℝ)| :=
    tsum_nonneg fun i ↦ by split_ifs <;> positivity
  exact h0.trans (le_biSup_Icc hM (fun y _ ↦ tsum_T3_term_le hq y) hp_mem)

/-- Bound on $|S_q^{(3)}(x)|$ by $T_3(q, p, \alpha)$ on $[p - \alpha, p + \alpha]$. -/
theorem abs_iteratedDeriv_three_rawSumReal_le_T3 {q : ℝ} (hq : 1 < q) (p : ℕ) {α x : ℝ}
    (hx : x ∈ Set.Icc ((p : ℝ) - α) ((p : ℝ) + α)) :
    |iteratedDeriv 3 (rawSumReal q) x| ≤ T3 q p α := by
  rw [iteratedDeriv_rawSumReal_eq_tsum hq 3 x, T3_def]
  have hq0 : 0 ≤ q := by linarith
  have hnorm_sum : Summable (fun i : ℕ ↦ ‖if i < 2 then (0 : ℝ) else
      q ^ (-(i : ℝ)) * iteratedDeriv 3 (fun t ↦ phiReal t i) x‖) := by
    refine (summable_T3_term hq x).congr fun i ↦ ?_
    split_ifs <;> [simp; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hq0 _)]]
  have h1 : |∑' i : ℕ, if i < 2 then 0 else
      q ^ (-(i : ℝ)) * iteratedDeriv 3 (fun t ↦ phiReal t i) x| ≤
      ∑' i : ℕ, if i < 2 then 0 else
        q ^ (-(i : ℝ)) * |iteratedDeriv 3 (fun t ↦ phiReal t i) x| := by
    refine (norm_tsum_le_tsum_norm hnorm_sum).trans_eq (tsum_congr fun i ↦ ?_)
    split_ifs <;> [simp; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hq0 _)]]
  have hM : 0 ≤ (8 * π ^ 3) * (1 / (q * (q - 1))) := by positivity [sub_nonneg.mpr hq.le]
  exact h1.trans (le_biSup_Icc hM (fun y _ ↦ tsum_T3_term_le hq y) hx)

/-- Tighter uniform third-derivative bound near primes using
$\sum_{i \ge 2} q^{-i} = \frac{1}{q(q-1)}$. -/
theorem T3_le_tight {q : ℝ} (hq : 1 < q) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {α : ℝ} (hα : α ∈ Set.Ioc 0 (1 / 2)) :
    let B : ℝ := (2 - π * α)⁻¹
    T3 q p α ≤ (π ^ 3 / (q * (q - 1))) * (4 * B ^ 2 + 12 * B ^ 3 + 18 * B ^ 4 + 24 * B ^ 5) +
      localThirdDerivSup p α * q ^ (-5 : ℝ) := by
  intro B
  have hpi_alpha : π * α < 2 := by
    have : π * α ≤ π * (1 / 2) := mul_le_mul_of_nonneg_left hα.2 Real.pi_pos.le
    linarith [Real.pi_lt_d2]
  have hB_pos : 0 < B := inv_pos.mpr (sub_pos.mpr hpi_alpha)
  have hloc_nonneg : 0 ≤ localThirdDerivSup p α := by
    rw [localThirdDerivSup_def]
    have hp_mem : (p : ℝ) ∈ Set.Icc ((p : ℝ) - α) ((p : ℝ) + α) :=
      ⟨by linarith [hα.1], by linarith [hα.1]⟩
    exact (abs_nonneg _).trans (le_biSup_Icc (by positivity : (0 : ℝ) ≤ 8 * π ^ 3)
      (fun y _ ↦ (abs_iteratedDeriv_phiReal_le 3 y p).trans_eq (by ring)) hp_mem)
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hrhs_nonneg : 0 ≤ (π ^ 3 / (q * (q - 1))) *
      (4 * B ^ 2 + 12 * B ^ 3 + 18 * B ^ 4 + 24 * B ^ 5) +
      localThirdDerivSup p α * q ^ (-5 : ℝ) := by positivity
  rw [T3_def]
  refine Real.iSup_le (fun x ↦ Real.iSup_le (fun hx ↦ ?_) hrhs_nonneg) hrhs_nonneg
  let f : ℕ → ℝ := fun i ↦
    if i < 2 then 0 else q ^ (-(i : ℝ)) * |iteratedDeriv 3 (fun t ↦ phiReal t i) x|
  have hf_sum : Summable f := summable_T3_term hq x
  let f_no_p : ℕ → ℝ := fun i ↦ if i = p then 0 else f i
  have hf_no_p_sum : Summable f_no_p := by
    refine Summable.of_nonneg_of_le (fun i ↦ by dsimp [f_no_p, f]; split_ifs <;> positivity)
      (fun i ↦ ?_) hf_sum
    dsimp [f_no_p, f]; split_ifs <;> first | positivity | exact le_rfl
  have hsplit : ∑' i : ℕ, f i = f p + ∑' i : ℕ, f_no_p i := by
    let g : ℕ → ℝ := fun i ↦ if i = p then f p else 0
    have hg_sum : Summable g := summable_of_ne_finset_zero (s := {p}) fun i hi ↦ by
      simp only [Finset.mem_singleton] at hi; dsimp [g]; rw [ite_eq_right hi]
    have hg_tsum : ∑' i : ℕ, g i = f p := by
      rw [tsum_eq_single p (fun i hi ↦ by dsimp [g]; rw [ite_eq_right hi])]
      simp [g]
    rw [← hg_tsum, ← hg_sum.tsum_add hf_no_p_sum]
    refine tsum_congr fun i ↦ ?_; dsimp [g, f_no_p]; split_ifs with h <;> simp [h]
  change ∑' i : ℕ, f i ≤ _; rw [hsplit]
  have hfp_le : f p ≤ localThirdDerivSup p α * q ^ (-5 : ℝ) := by
    dsimp [f]; rw [ite_eq_right (by omega)]
    have hloc : |iteratedDeriv 3 (fun t ↦ phiReal t p) x| ≤ localThirdDerivSup p α := by
      rw [localThirdDerivSup_def]
      exact le_biSup_Icc (by positivity : (0 : ℝ) ≤ 8 * π ^ 3)
        (fun y _ ↦ (abs_iteratedDeriv_phiReal_le 3 y p).trans_eq (by ring)) hx
    have hqp : q ^ (-(p : ℝ)) ≤ q ^ (-5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hq.le
        (by simp only [neg_le_neg_iff, Nat.ofNat_le_cast]; exact hp5)
    calc q ^ (-(p : ℝ)) * |iteratedDeriv 3 (fun t ↦ phiReal t p) x|
      _ ≤ q ^ (-5 : ℝ) * localThirdDerivSup p α :=
          mul_le_mul hqp hloc (abs_nonneg _) (by positivity)
      _ = localThirdDerivSup p α * q ^ (-5 : ℝ) := by ring
  let M : ℝ := π ^ 3 * (4 * B ^ 2 + 12 * B ^ 3 + 18 * B ^ 4 + 24 * B ^ 5)
  have hnop_le : ∑' i : ℕ, f_no_p i ≤ (π ^ 3 / (q * (q - 1))) *
      (4 * B ^ 2 + 12 * B ^ 3 + 18 * B ^ 4 + 24 * B ^ 5) := by
    have hgeom : (∑' i : ℕ, (if i < 2 then (0 : ℝ) else q ^ (-(i : ℝ))) * M) =
        (π ^ 3 / (q * (q - 1))) * (4 * B ^ 2 + 12 * B ^ 3 + 18 * B ^ 4 + 24 * B ^ 5) := by
      rw [tsum_mul_right, tsum_ite_two_rpow_neg hq]; dsimp [M]; ring
    rw [← hgeom]
    refine hf_no_p_sum.tsum_le_tsum (fun i ↦ ?_) ((summable_ite_two_rpow_neg hq).mul_right M)
    dsimp [f_no_p, f]
    split_ifs with hne hi
    · positivity
    · positivity
    · positivity
    · have hi2 : 2 ≤ i := by omega
      have hi1 : 1 ≤ i := by omega
      have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi1
      have hnd : ¬ ((i : ℤ) ∣ (p : ℤ)) := fun hd ↦ by
        rcases hp.eq_one_or_self_of_dvd i (Int.ofNat_dvd.mp hd) with h1 | hp_eq <;> omega
      have hsin_p : 2 / (i : ℝ) ≤ |Real.sin (π * (p : ℝ) / (i : ℝ))| := by
        simpa using two_div_le_abs_sin_pi_div_of_not_dvd hi2 hnd
      have hsin_diff : |Real.sin (π * (p : ℝ) / (i : ℝ)) - Real.sin (π * x / (i : ℝ))| ≤
          π * α / (i : ℝ) := by
        refine (Real.abs_sin_sub_sin_le _ _).trans ?_
        have harg : π * (p : ℝ) / (i : ℝ) - π * x / (i : ℝ) = (π / (i : ℝ)) * ((p : ℝ) - x) := by
          ring
        have hx_dist : |(p : ℝ) - x| ≤ α := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
        rw [harg, abs_mul, abs_of_pos (by positivity)]
        calc (π / (i : ℝ)) * |(p : ℝ) - x| ≤ (π / (i : ℝ)) * α := by gcongr
          _ = π * α / (i : ℝ) := by ring
      have hsin_x : 1 / (B * (i : ℝ)) ≤ |Real.sin (π * x / (i : ℝ))| := by
        have h1 : 1 / (B * (i : ℝ)) = (2 - π * α) / (i : ℝ) := by
          dsimp [B]; field_simp [hi_pos.ne']
        rw [h1]
        have htri := abs_sub_abs_le_abs_sub (Real.sin (π * (p : ℝ) / (i : ℝ)))
          (Real.sin (π * x / (i : ℝ)))
        have h2 : (2 - π * α) / (i : ℝ) = 2 / (i : ℝ) - π * α / (i : ℝ) := by ring
        linarith
      exact mul_le_mul_of_nonneg_left
        (abs_iteratedDeriv_phiReal_le_of_sin_ge hi1 hB_pos hsin_x).2.2.2 (by positivity)
  linarith

/-- Uniform third-derivative bound near primes (`lem:third-derivative-uniform`):
$T_3(q, p, \alpha) \le \frac{\pi^3}{q-1}(4 B^2 + 12 B^3 + 18 B^4 + 24 B^5) +
C_{\mathrm{loc}}(p, \alpha) q^{-5}$ with $B = (2 - \pi\alpha)^{-1}$. -/
theorem T3_le {q : ℝ} (hq : 1 < q) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {α : ℝ} (hα : α ∈ Set.Ioc 0 (1 / 2)) :
    let B : ℝ := (2 - π * α)⁻¹
    T3 q p α ≤ (π ^ 3 / (q - 1)) * (4 * B ^ 2 + 12 * B ^ 3 + 18 * B ^ 4 + 24 * B ^ 5) +
      localThirdDerivSup p α * q ^ (-5 : ℝ) := by
  intro B
  have htight := T3_le_tight hq hp hp5 hα
  have hB_pos : 0 < B := inv_pos.mpr (sub_pos.mpr (by
    have : π * α ≤ π * (1 / 2) := mul_le_mul_of_nonneg_left hα.2 Real.pi_pos.le
    linarith [Real.pi_lt_d2]))
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hfrac : π ^ 3 / (q * (q - 1)) ≤ π ^ 3 / (q - 1) :=
    div_le_div_of_nonneg_left (by positivity) hq1 (le_mul_of_one_le_left hq1.le hq.le)
  have hpoly : 0 ≤ 4 * B ^ 2 + 12 * B ^ 3 + 18 * B ^ 4 + 24 * B ^ 5 := by positivity
  linarith [mul_le_mul_of_nonneg_right hfrac hpoly]

end Papers.arxiv_2509_12297
