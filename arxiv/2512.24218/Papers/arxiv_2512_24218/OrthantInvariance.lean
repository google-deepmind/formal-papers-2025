module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yuhki Hosoya, "An Equivalence Result on the
Order of Differentiability in Frobenius' Theorem", arXiv:2512.24218 (v3),
https://arxiv.org/abs/2512.24218 (DOI: 10.23952/cot.2027.11). Original paper copyright (c)
2025-2026 Yuhki Hosoya, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2512_24218.Defs
public import Papers.arxiv_2512_24218.EuclideanDefs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2512_24218.InvarianceLevelSets
import Papers.arxiv_2512_24218.NormalSolutionLemmas

/-!
# Monotonicity and Level-Set Invariance on Nonnegative-Orthant Product Domains (Corollary 2)

Formalization of Corollary 2 of Yuhki Hosoya's "An Equivalence Result on the
Order of Differentiability in Frobenius' Theorem" (`arXiv:2512.24218v3`), proving vector
monotonicity, connectedness of every level set, and global monotone-transformation invariance on
product-interval domains `I^n` when `g : I^n → ℝ^n_+ \ {0}`.

## Main declarations

- `TotalDiffEq.isIncreasingVecOn_of_isRegularSolution_of_nonnegOrthant`
- `TotalDiffEq.isIncreasingVecOn_or_isDecreasingVecOn_of_isNormalSolution_of_nonnegOrthant`
- `TotalDiffEq.isConnected_levelSet_of_isNormalSolution_of_nonnegOrthant`
- `TotalDiffEq.isPreconnected_levelSet_of_isNormalSolution_of_nonnegOrthant`
- `TotalDiffEq.isIncreasingTransformOn_of_isRegularSolution_of_nonnegOrthant`
- `TotalDiffEq.isMonotoneTransformOn_of_isNormalSolution_of_nonnegOrthant`

## Source correspondence

Read against `LI4.tex` (`arXiv:2512.24218v3`):
- Section 3.3, Corollary 2 (`\label{COR2}`, lines 384-399): vector monotonicity, level-set
  connectedness, and global monotone-transformation invariance on product-interval domains `I^n`
  when `g : I^n → ℝ^n_+ \ {0}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric Module Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2512_24218

namespace TotalDiffEq

section Helpers

private lemma inner_pos_of_nonnegOrthant_ne_zero_of_vecStrictLt {n : ℕ}
    {v d : EuclideanSpace ℝ (Fin n)} (hv_nonneg : v ∈ nonnegOrthant n) (hv_ne : v ≠ 0)
    (hd : VecStrictLt 0 d) :
    0 < ⟪v, d⟫ := by
  have hterm_nonneg : ∀ i : Fin n, 0 ≤ d i * v i := fun i ↦
    mul_nonneg (hd i).le (hv_nonneg i)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, v i₀ ≠ 0 := by
    by_contra! hzero
    exact hv_ne (by ext i; exact hzero i)
  have hi₀_pos : 0 < d i₀ * v i₀ :=
    mul_pos (hd i₀) (lt_of_le_of_ne (hv_nonneg i₀) (Ne.symm hi₀))
  rw [PiLp.inner_apply]
  exact Finset.sum_pos' (fun i _ ↦ hterm_nonneg i) ⟨i₀, Finset.mem_univ i₀, hi₀_pos⟩

private lemma convex_pi_interval {n : ℕ} {I : Set ℝ} (hI : Convex ℝ I) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I} := by
  intro x hx y hy a b ha hb hab i
  exact hI (hx i) (hy i) ha hb hab

private lemma isOpen_pi_interval {n : ℕ} {I : Set ℝ} (hI : IsOpen I) :
    IsOpen {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I} := by
  have heq : {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I} =
      ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' I := by
    ext x; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ hI.preimage (PiLp.continuous_apply 2 _ i)

private lemma isConnected_pi_interval {n : ℕ} {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_ne : I.Nonempty) :
    IsConnected {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I} := by
  obtain ⟨c, hc⟩ := hI_ne
  exact ⟨⟨WithLp.toLp 2 fun _ ↦ c, fun _ ↦ hc⟩, (convex_pi_interval hI_conv).isPreconnected⟩

private def levelJoinCurve {n : ℕ} (z' w' x y : EuclideanSpace ℝ (Fin n)) (t s : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  ((1 - t) • x + t • y) +
    max (-s) 0 • (z' - ((1 - t) • x + t • y)) +
    max s 0 • (w' - ((1 - t) • x + t • y))

private lemma continuous_levelJoinCurve {n : ℕ} (z' w' x y : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun p : ℝ × ℝ ↦ levelJoinCurve z' w' x y p.1 p.2) := by
  unfold levelJoinCurve
  fun_prop

private lemma levelJoinCurve_zero {n : ℕ} (z' w' x y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    levelJoinCurve z' w' x y t 0 = (1 - t) • x + t • y := by
  simp [levelJoinCurve]

private lemma levelJoinCurve_neg_one {n : ℕ} (z' w' x y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    levelJoinCurve z' w' x y t (-1) = z' := by
  simp [levelJoinCurve]

private lemma levelJoinCurve_one {n : ℕ} (z' w' x y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    levelJoinCurve z' w' x y t 1 = w' := by
  simp [levelJoinCurve]

private lemma levelJoinCurve_mem_convex {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_conv : Convex ℝ U) {z' w' x y : EuclideanSpace ℝ (Fin n)}
    (hz' : z' ∈ U) (hw' : w' ∈ U) (hx : x ∈ U) (hy : y ∈ U)
    {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (-1 : ℝ) 1) :
    levelJoinCurve z' w' x y t s ∈ U := by
  have hmU : (1 - t) • x + t • y ∈ U :=
    hU_conv hx hy (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  rcases le_or_gt s 0 with hs0 | hs0
  · have heq : levelJoinCurve z' w' x y t s = (1 + s) • ((1 - t) • x + t • y) + (-s) • z' := by
      simp only [levelJoinCurve, max_eq_left (neg_nonneg.2 hs0), max_eq_right hs0, zero_smul,
        add_zero]
      module
    rw [heq]
    exact hU_conv hmU hz' (by linarith [hs.1]) (neg_nonneg.2 hs0) (by ring)
  · have heq : levelJoinCurve z' w' x y t s = (1 - s) • ((1 - t) • x + t • y) + s • w' := by
      simp only [levelJoinCurve, max_eq_right (neg_nonpos.2 hs0.le), max_eq_left hs0.le,
        zero_smul, add_zero]
      module
    rw [heq]
    exact hU_conv hmU hw' (sub_nonneg.2 hs.2) hs0.le (by ring)

private lemma levelJoinCurve_vecStrictLt {n : ℕ} {z' w' x y : EuclideanSpace ℝ (Fin n)}
    (hzx : VecStrictLt z' x) (hzy : VecStrictLt z' y)
    (hxw : VecStrictLt x w') (hyw : VecStrictLt y w')
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {s₁ s₂ : ℝ} (hs_lt : s₁ < s₂) :
    VecStrictLt (levelJoinCurve z' w' x y t s₁) (levelJoinCurve z' w' x y t s₂) := by
  intro i
  let m : ℝ := (1 - t) * x i + t * y i
  have hzm : 0 < m - z' i := by
    have h1 : (1 - t) * z' i + t * z' i = z' i := by ring
    dsimp only [m]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simpa using sub_pos.2 (hzx i)
    · have hlt := add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left (hzx i).le (sub_nonneg.2 ht.2))
        (mul_lt_mul_of_pos_left (hzy i) ht_pos)
      linarith
  have hmw : 0 < w' i - m := by
    have h1 : (1 - t) * w' i + t * w' i = w' i := by ring
    dsimp only [m]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simpa using sub_pos.2 (hxw i)
    · have hlt := add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left (hxw i).le (sub_nonneg.2 ht.2))
        (mul_lt_mul_of_pos_left (hyw i) ht_pos)
      linarith
  let ψ : ℝ → ℝ := fun s ↦ m + max (-s) 0 * (z' i - m) + max s 0 * (w' i - m)
  have hψ_eq (s : ℝ) : levelJoinCurve z' w' x y t s i = ψ s := by
    simp [levelJoinCurve, ψ, m]
  have hψ_nonpos {s : ℝ} (hs : s ≤ 0) : ψ s = m + s * (m - z' i) := by
    simp only [ψ, max_eq_left (neg_nonneg.2 hs), max_eq_right hs, zero_mul, add_zero]
    ring
  have hψ_nonneg {s : ℝ} (hs : 0 ≤ s) : ψ s = m + s * (w' i - m) := by
    simp only [ψ, max_eq_right (neg_nonpos.2 hs), max_eq_left hs, zero_mul, add_zero]
  rw [hψ_eq, hψ_eq]
  rcases le_or_gt s₂ 0 with hs₂ | hs₂
  · rw [hψ_nonpos (hs_lt.le.trans hs₂), hψ_nonpos hs₂]
    linarith [mul_lt_mul_of_pos_right hs_lt hzm]
  · rcases le_or_gt s₁ 0 with hs₁ | hs₁
    · rw [hψ_nonpos hs₁, hψ_nonneg hs₂.le]
      have h1 : s₁ * (m - z' i) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs₁ hzm.le
      have h2 : 0 < s₂ * (w' i - m) := mul_pos hs₂ hmw
      linarith
    · rw [hψ_nonneg hs₁.le, hψ_nonneg hs₂.le]
      linarith [mul_lt_mul_of_pos_right hs_lt hmw]

private lemma levelJoin_strictMonoOn {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_conv : Convex ℝ U) {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_inc : IsIncreasingVecOn U u₀)
    {z' w' x y : EuclideanSpace ℝ (Fin n)}
    (hz'U : z' ∈ U) (hw'U : w' ∈ U) (hx : x ∈ U) (hy : y ∈ U)
    (hz'_lt_x : VecStrictLt z' x) (hz'_lt_y : VecStrictLt z' y)
    (hx_lt_w' : VecStrictLt x w') (hy_lt_w' : VecStrictLt y w')
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (fun s : ℝ ↦ u₀ (levelJoinCurve z' w' x y t s)) (Icc (-1) 1) :=
  fun s₁ hs₁ s₂ hs₂ hlt ↦ hu₀_inc
    (levelJoinCurve z' w' x y t s₂)
    (levelJoinCurve_mem_convex hU_conv hz'U hw'U hx hy ht hs₂)
    (levelJoinCurve z' w' x y t s₁)
    (levelJoinCurve_mem_convex hU_conv hz'U hw'U hx hy ht hs₁)
    (levelJoinCurve_vecStrictLt hz'_lt_x hz'_lt_y hx_lt_w' hy_lt_w' ht hlt)

private lemma levelJoin_param_exists {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_conv : Convex ℝ U) {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_cont : ContinuousOn u₀ U)
    {c₀ : ℝ} {z' w' x y : EuclideanSpace ℝ (Fin n)}
    (hz'U : z' ∈ U) (hw'U : w' ∈ U) (hx : x ∈ U) (hy : y ∈ U)
    (huz' : u₀ z' < c₀) (huw' : c₀ < u₀ w') :
    ∃ σ : ℝ → ℝ, ∀ t ∈ Icc (0 : ℝ) 1,
      σ t ∈ Icc (-1 : ℝ) 1 ∧ u₀ (levelJoinCurve z' w' x y t (σ t)) = c₀ := by
  have hq_cont := continuous_levelJoinCurve z' w' x y
  have hex_s : ∀ t : ℝ, ∃ s : ℝ, t ∈ Icc (0 : ℝ) 1 →
      s ∈ Icc (-1 : ℝ) 1 ∧ u₀ (levelJoinCurve z' w' x y t s) = c₀ := by
    intro t
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · have hcont_s : ContinuousOn (fun s : ℝ ↦ u₀ (levelJoinCurve z' w' x y t s)) (Icc (-1) 1) :=
        hu₀_cont.comp (hq_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
          fun s hs ↦ levelJoinCurve_mem_convex hU_conv hz'U hw'U hx hy ht hs
      have ha : u₀ (levelJoinCurve z' w' x y t (-1)) ≤ c₀ := by
        rw [levelJoinCurve_neg_one]; exact huz'.le
      have hb : c₀ ≤ u₀ (levelJoinCurve z' w' x y t 1) := by
        rw [levelJoinCurve_one]; exact huw'.le
      obtain ⟨s, hs, heq⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hcont_s ⟨ha, hb⟩
      exact ⟨s, fun _ ↦ ⟨hs, heq⟩⟩
    · exact ⟨0, fun h ↦ absurd h ht⟩
  exact ⟨fun t ↦ Classical.choose (hex_s t), fun t ht ↦ Classical.choose_spec (hex_s t) ht⟩

private lemma levelJoin_param_continuousOn {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_conv : Convex ℝ U) {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_cont : ContinuousOn u₀ U) (hu₀_inc : IsIncreasingVecOn U u₀)
    {c₀ : ℝ} {z' w' x y : EuclideanSpace ℝ (Fin n)}
    (hz'U : z' ∈ U) (hw'U : w' ∈ U) (hx : x ∈ U) (hy : y ∈ U)
    (hz'_lt_x : VecStrictLt z' x) (hz'_lt_y : VecStrictLt z' y)
    (hx_lt_w' : VecStrictLt x w') (hy_lt_w' : VecStrictLt y w')
    (huz' : u₀ z' < c₀) (huw' : c₀ < u₀ w')
    (σ : ℝ → ℝ) (hσ_spec : ∀ t ∈ Icc (0 : ℝ) 1,
      σ t ∈ Icc (-1 : ℝ) 1 ∧ u₀ (levelJoinCurve z' w' x y t (σ t)) = c₀) :
    ContinuousOn σ (Icc 0 1) := by
  have hq_cont := continuous_levelJoinCurve z' w' x y
  have hq_strict_u : ∀ t ∈ Icc (0 : ℝ) 1,
      StrictMonoOn (fun s : ℝ ↦ u₀ (levelJoinCurve z' w' x y t s)) (Icc (-1) 1) :=
    fun t ht ↦ levelJoin_strictMonoOn hU_conv hu₀_inc hz'U hw'U hx hy
      hz'_lt_x hz'_lt_y hx_lt_w' hy_lt_w' ht
  have hσ_Ioo : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Ioo (-1 : ℝ) 1 := by
    intro t ht
    obtain ⟨hs_icc, hs_eq⟩ := hσ_spec t ht
    have hne1 : σ t ≠ -1 := fun h ↦ by
      rw [h, levelJoinCurve_neg_one] at hs_eq; linarith
    have hne2 : σ t ≠ 1 := fun h ↦ by
      rw [h, levelJoinCurve_one] at hs_eq; linarith
    exact ⟨lt_of_le_of_ne hs_icc.1 hne1.symm, lt_of_le_of_ne hs_icc.2 hne2⟩
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ δ hδ
  have hs0_ioo := hσ_Ioo t₀ ht₀
  let s_lo : ℝ := max ((-1 + σ t₀) / 2) (σ t₀ - δ / 2)
  let s_hi : ℝ := min ((σ t₀ + 1) / 2) (σ t₀ + δ / 2)
  have hs_lo_lt : s_lo < σ t₀ := max_lt (by linarith [hs0_ioo.1]) (by linarith)
  have hs_hi_gt : σ t₀ < s_hi := lt_min (by linarith [hs0_ioo.2]) (by linarith)
  have hs_lo_icc : s_lo ∈ Icc (-1 : ℝ) 1 :=
    ⟨le_trans (by linarith [hs0_ioo.1]) (le_max_left _ _), (hs_lo_lt.trans hs0_ioo.2).le⟩
  have hs_hi_icc : s_hi ∈ Icc (-1 : ℝ) 1 :=
    ⟨(hs0_ioo.1.trans hs_hi_gt).le, le_trans (min_le_left _ _) (by linarith [hs0_ioo.2])⟩
  have hlt_lo : u₀ (levelJoinCurve z' w' x y t₀ s_lo) < c₀ := by
    rw [← (hσ_spec t₀ ht₀).2]
    exact hq_strict_u t₀ ht₀ hs_lo_icc (hσ_spec t₀ ht₀).1 hs_lo_lt
  have hlt_hi : c₀ < u₀ (levelJoinCurve z' w' x y t₀ s_hi) := by
    rw [← (hσ_spec t₀ ht₀).2]
    exact hq_strict_u t₀ ht₀ (hσ_spec t₀ ht₀).1 hs_hi_icc hs_hi_gt
  have hc_lo_t : ContinuousOn (fun t : ℝ ↦ u₀ (levelJoinCurve z' w' x y t s_lo)) (Icc 0 1) :=
    hu₀_cont.comp (hq_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
      fun t ht ↦ levelJoinCurve_mem_convex hU_conv hz'U hw'U hx hy ht hs_lo_icc
  have hc_hi_t : ContinuousOn (fun t : ℝ ↦ u₀ (levelJoinCurve z' w' x y t s_hi)) (Icc 0 1) :=
    hu₀_cont.comp (hq_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
      fun t ht ↦ levelJoinCurve_mem_convex hU_conv hz'U hw'U hx hy ht hs_hi_icc
  have hnhds : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] t₀,
      u₀ (levelJoinCurve z' w' x y t s_lo) < c₀ ∧ c₀ < u₀ (levelJoinCurve z' w' x y t s_hi) :=
    ((hc_lo_t t₀ ht₀).eventually (isOpen_Iio.mem_nhds hlt_lo)).and
      ((hc_hi_t t₀ ht₀).eventually (isOpen_Ioi.mem_nhds hlt_hi))
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhdsWithin_iff.1 hnhds
  refine ⟨ρ, hρ, fun t ht hdist ↦ ?_⟩
  obtain ⟨ht_lo, ht_hi⟩ := hρ_sub ⟨hdist, ht⟩
  have hσt := hσ_spec t ht
  have hlt1 : s_lo < σ t := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hgt
    · have heq' := hσt.2; rw [heq] at heq'; linarith
    · have := hq_strict_u t ht hσt.1 hs_lo_icc hgt
      linarith [hσt.2]
  have hlt2 : σ t < s_hi := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hgt
    · have heq' := hσt.2; rw [← heq] at heq'; linarith
    · have := hq_strict_u t ht hs_hi_icc hσt.1 hgt
      linarith [hσt.2]
  rw [Real.dist_eq, abs_sub_lt_iff]
  have h_lo_bound : σ t₀ - δ / 2 ≤ s_lo := le_max_right _ _
  have h_hi_bound : s_hi ≤ σ t₀ + δ / 2 := min_le_right _ _
  exact ⟨by linarith, by linarith⟩

private lemma levelJoin_param_endpoints {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_conv : Convex ℝ U) {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_inc : IsIncreasingVecOn U u₀)
    {c₀ : ℝ} {z' w' x y : EuclideanSpace ℝ (Fin n)}
    (hz'U : z' ∈ U) (hw'U : w' ∈ U) (hx : x ∈ U) (hy : y ∈ U)
    (hz'_lt_x : VecStrictLt z' x) (hz'_lt_y : VecStrictLt z' y)
    (hx_lt_w' : VecStrictLt x w') (hy_lt_w' : VecStrictLt y w')
    (hux : u₀ x = c₀) (huy : u₀ y = c₀)
    (σ : ℝ → ℝ) (hσ_spec : ∀ t ∈ Icc (0 : ℝ) 1,
      σ t ∈ Icc (-1 : ℝ) 1 ∧ u₀ (levelJoinCurve z' w' x y t (σ t)) = c₀) :
    σ 0 = 0 ∧ σ 1 = 0 := by
  have h0 := hσ_spec 0 (left_mem_Icc.2 zero_le_one)
  have h1 := hσ_spec 1 (right_mem_Icc.2 zero_le_one)
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hm0 := levelJoin_strictMonoOn hU_conv hu₀_inc hz'U hw'U hx hy
    hz'_lt_x hz'_lt_y hx_lt_w' hy_lt_w' (left_mem_Icc.2 zero_le_one)
  have hm1 := levelJoin_strictMonoOn hU_conv hu₀_inc hz'U hw'U hx hy
    hz'_lt_x hz'_lt_y hx_lt_w' hy_lt_w' (right_mem_Icc.2 zero_le_one)
  have hu00 : u₀ (levelJoinCurve z' w' x y 0 0) = c₀ := by
    rw [levelJoinCurve_zero, sub_zero, one_smul, zero_smul, add_zero]
    exact hux
  have hu10 : u₀ (levelJoinCurve z' w' x y 1 0) = c₀ := by
    rw [levelJoinCurve_zero, sub_self, zero_smul, one_smul, zero_add]
    exact huy
  exact ⟨hm0.injOn h0.1 h00 (h0.2.trans hu00.symm),
    hm1.injOn h1.1 h00 (h1.2.trans hu10.symm)⟩

private lemma levelJoin_exists_path {n : ℕ} (z' w' x y : EuclideanSpace ℝ (Fin n))
    (σ : ℝ → ℝ) (hσ_cont : ContinuousOn σ (Icc 0 1)) (hσ0 : σ 0 = 0) (hσ1 : σ 1 = 0) :
    ∃ γ : Path x y, ∀ t : unitInterval, γ t = levelJoinCurve z' w' x y t.1 (σ t.1) := by
  have ht_cont : Continuous (fun t : unitInterval ↦ t.1) := continuous_subtype_val
  have hσ_res_cont : Continuous (fun t : unitInterval ↦ σ t.1) :=
    hσ_cont.comp_continuous continuous_subtype_val fun t ↦ t.2
  have hm_cont : Continuous (fun t : unitInterval ↦ (1 - t.1) • x + t.1 • y) :=
    ((continuous_const.sub ht_cont).smul continuous_const).add (ht_cont.smul continuous_const)
  have hs1 : Continuous (fun t : unitInterval ↦ max (-σ t.1) 0) :=
    hσ_res_cont.neg.max continuous_const
  have hs2 : Continuous (fun t : unitInterval ↦ max (σ t.1) 0) :=
    hσ_res_cont.max continuous_const
  have hγ_cont : Continuous (fun t : unitInterval ↦ levelJoinCurve z' w' x y t.1 (σ t.1)) :=
    (hm_cont.add (hs1.smul (continuous_const.sub hm_cont))).add
      (hs2.smul (continuous_const.sub hm_cont))
  have hzero : ((0 : unitInterval) : ℝ) = 0 := by simp
  have hone : ((1 : unitInterval) : ℝ) = 1 := by simp
  refine ⟨⟨⟨fun t ↦ levelJoinCurve z' w' x y t.1 (σ t.1), hγ_cont⟩, ?_, ?_⟩, fun _ ↦ rfl⟩
  · change levelJoinCurve z' w' x y ((0 : unitInterval) : ℝ) (σ ((0 : unitInterval) : ℝ)) = x
    rw [hzero, hσ0, levelJoinCurve_zero, sub_zero, one_smul, zero_smul, add_zero]
  · change levelJoinCurve z' w' x y ((1 : unitInterval) : ℝ) (σ ((1 : unitInterval) : ℝ)) = y
    rw [hone, hσ1, levelJoinCurve_zero, sub_self, zero_smul, one_smul, zero_add]

private lemma exists_joinedIn_levelSet_of_bounds {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_conv : Convex ℝ U)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_cont : ContinuousOn u₀ U)
    (hu₀_inc : IsIncreasingVecOn U u₀)
    {c₀ : ℝ} {z' w' x y : EuclideanSpace ℝ (Fin n)}
    (hz'U : z' ∈ U) (hw'U : w' ∈ U) (hx : x ∈ U) (hy : y ∈ U)
    (hz'_lt_x : VecStrictLt z' x) (hz'_lt_y : VecStrictLt z' y)
    (hx_lt_w' : VecStrictLt x w') (hy_lt_w' : VecStrictLt y w')
    (hux : u₀ x = c₀) (huy : u₀ y = c₀) (huz' : u₀ z' < c₀) (huw' : c₀ < u₀ w') :
    JoinedIn {x ∈ U | u₀ x = c₀} x y := by
  obtain ⟨σ, hσ_spec⟩ := levelJoin_param_exists hU_conv hu₀_cont hz'U hw'U hx hy huz' huw'
  have hσ_cont : ContinuousOn σ (Icc 0 1) :=
    levelJoin_param_continuousOn hU_conv hu₀_cont hu₀_inc hz'U hw'U hx hy
      hz'_lt_x hz'_lt_y hx_lt_w' hy_lt_w' huz' huw' σ hσ_spec
  obtain ⟨hσ0, hσ1⟩ := levelJoin_param_endpoints hU_conv hu₀_inc hz'U hw'U hx hy
    hz'_lt_x hz'_lt_y hx_lt_w' hy_lt_w' hux huy σ hσ_spec
  obtain ⟨γ, hγ_eq⟩ := levelJoin_exists_path z' w' x y σ hσ_cont hσ0 hσ1
  refine ⟨γ, fun t ↦ ?_⟩
  rw [hγ_eq t]
  have hσt := hσ_spec t.1 t.2
  exact ⟨levelJoinCurve_mem_convex hU_conv hz'U hw'U hx hy t.2 hσt.1, hσt.2⟩

private lemma exists_joinedIn_levelSet_of_isIncreasingVecOn {n : ℕ}
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_cont : ContinuousOn u₀ {x | ∀ i, x i ∈ I})
    (hu₀_inc : IsIncreasingVecOn {x | ∀ i, x i ∈ I} u₀)
    {c₀ : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ {x | ∀ i, x i ∈ I}) (hy : y ∈ {x | ∀ i, x i ∈ I})
    (hux : u₀ x = c₀) (huy : u₀ y = c₀) :
    JoinedIn {x ∈ {x | ∀ i, x i ∈ I} | u₀ x = c₀} x y := by
  let U : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, x i ∈ I}
  have hU_open : IsOpen U := isOpen_pi_interval hI_open
  have hU_conv : Convex ℝ U := convex_pi_interval hI_conv
  let zMin : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ min (x i) (y i)
  let wMax : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ max (x i) (y i)
  have hzMinU : zMin ∈ U := fun i ↦ by
    change min (x i) (y i) ∈ I
    rcases min_choice (x i) (y i) with h | h <;> rw [h]
    · exact hx i
    · exact hy i
  have hwMaxU : wMax ∈ U := fun i ↦ by
    change max (x i) (y i) ∈ I
    rcases max_choice (x i) (y i) with h | h <;> rw [h]
    · exact hx i
    · exact hy i
  let onesVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ ↦ 1
  have hz_cont : Continuous (fun t : ℝ ↦ zMin - t • onesVec) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hw_cont : Continuous (fun t : ℝ ↦ wMax + t • onesVec) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hnhds_z : (fun t : ℝ ↦ zMin - t • onesVec) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
    hz_cont.continuousAt.tendsto.eventually (hU_open.mem_nhds (by simpa using hzMinU))
  have hnhds_w : (fun t : ℝ ↦ wMax + t • onesVec) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
    hw_cont.continuousAt.tendsto.eventually (hU_open.mem_nhds (by simpa using hwMaxU))
  obtain ⟨ε, hε_pos, hε_mem⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hnhds_z hnhds_w)
  let e : ℝ := ε / 2
  have he_pos : 0 < e := half_pos hε_pos
  have he_ball : e ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos he_pos]
    exact half_lt_self hε_pos
  let z' : EuclideanSpace ℝ (Fin n) := zMin - e • onesVec
  let w' : EuclideanSpace ℝ (Fin n) := wMax + e • onesVec
  have hz'U : z' ∈ U := (hε_mem he_ball).1
  have hw'U : w' ∈ U := (hε_mem he_ball).2
  have hz'_lt_x : VecStrictLt z' x := fun i ↦ by
    change min (x i) (y i) - e * 1 < x i
    linarith [min_le_left (x i) (y i)]
  have hz'_lt_y : VecStrictLt z' y := fun i ↦ by
    change min (x i) (y i) - e * 1 < y i
    linarith [min_le_right (x i) (y i)]
  have hx_lt_w' : VecStrictLt x w' := fun i ↦ by
    change x i < max (x i) (y i) + e * 1
    linarith [le_max_left (x i) (y i)]
  have hy_lt_w' : VecStrictLt y w' := fun i ↦ by
    change y i < max (x i) (y i) + e * 1
    linarith [le_max_right (x i) (y i)]
  have huz' : u₀ z' < c₀ := hux ▸ hu₀_inc x hx z' hz'U hz'_lt_x
  have huw' : c₀ < u₀ w' := huy ▸ hu₀_inc w' hw'U y hy hy_lt_w'
  exact exists_joinedIn_levelSet_of_bounds hU_conv hu₀_cont hu₀_inc hz'U hw'U hx hy
    hz'_lt_x hz'_lt_y hx_lt_w' hy_lt_w' hux huy huz' huw'

end Helpers

/-! ### 1. Corollary 2 (`\label{COR2}`, `LI4.tex:384-399`) -/

section Corollary2

/-- **Corollary 2 (`\label{COR2}`, `LI4.tex:384-399`, part 1 — vector monotonicity):**
On a product-interval domain `U = {x | ∀ i, x i ∈ I}`, if `g : U → ℝ^n_+ \ {0}` is locally
Lipschitz, then every regular solution `u` on `U` is increasing (`y ≪ x → u y < u x`). -/
theorem isIncreasingVecOn_of_isRegularSolution_of_nonnegOrthant {n : ℕ}
    {I : Set ℝ} (hI_conv : Convex ℝ I)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I} g)
    (hg_nonneg : ∀ x ∈ {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I}, g x ∈ nonnegOrthant n)
    (hg0 : ∀ x ∈ {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I}, g x ≠ 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsRegularSolution {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I} g
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I} u) :
    IsIncreasingVecOn {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I} u := by
  let U : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, x i ∈ I}
  have hU_conv : Convex ℝ U := convex_pi_interval hI_conv
  intro x hx y hy hyx
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, y + t • (x - y) ∈ U := fun t ht ↦ by
    have heq : y + t • (x - y) = (1 - t) • y + t • x := by module
    rw [heq]
    exact hU_conv hy hx (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have hd_pos : VecStrictLt 0 (x - y) := fun i ↦ by
    simpa [sub_pos] using hyx i
  have hinner_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < ⟪g (y + t • (x - y)), x - y⟫ := fun t ht ↦
    inner_pos_of_nonnegOrthant_ne_zero_of_vecStrictLt
      (hg_nonneg _ (hseg t ht)) (hg0 _ (hseg t ht)) hd_pos
  have hmon : IsMonotoneIntervalOn (fun t : ℝ ↦ u (y + t • (x - y))) (Icc 0 1) :=
    isMonotoneIntervalOn_line_of_isNormalSolution hu.1 hseg fun t ht ↦ (hinner_pos t ht).ne'
  rcases isMonotoneIntervalOn_iff.1 hmon with hm | ha
  · simpa using hm (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
  · exfalso
    have hxy_inner : 0 < ⟪g y, x - y⟫ := by simpa using hinner_pos 0 (left_mem_Icc.2 zero_le_one)
    obtain ⟨δ, hδ, -, hloc_mono⟩ :=
      hu.strictMonoOn_around_zero_of_inner_pos hg_lip hg0 hy hxy_inner
    let s : ℝ := min (δ / 2) (1 / 2)
    have hs_pos : 0 < s := lt_min (half_pos hδ) (by norm_num)
    have hs_Icc : s ∈ Icc (0 : ℝ) 1 := ⟨hs_pos.le, (min_le_right _ _).trans (by norm_num)⟩
    have hs_Ioo : s ∈ Ioo (-δ) δ :=
      ⟨(neg_lt_zero.2 hδ).trans hs_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)⟩
    have h1 := hloc_mono ⟨neg_lt_zero.2 hδ, hδ⟩ hs_Ioo hs_pos
    have h2 := ha (left_mem_Icc.2 zero_le_one) hs_Icc hs_pos
    exact lt_asymm h1 h2

/-- Any normal solution on an open product-interval domain `U = {x | ∀ i, x i ∈ I}` for a locally
Lipschitz `g : U → ℝ^n_+ \ {0}` is either increasing or decreasing (`y ≪ x → u y < u x` or
`y ≪ x → u x < u y`). -/
theorem isIncreasingVecOn_or_isDecreasingVecOn_of_isNormalSolution_of_nonnegOrthant {n : ℕ}
    {I : Set ℝ} (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I} g)
    (hg_nonneg : ∀ x ∈ {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I}, g x ∈ nonnegOrthant n)
    (hg0 : ∀ x ∈ {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I}, g x ≠ 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsNormalSolution {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I} g
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I} u) :
    IsIncreasingVecOn {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I} u ∨
      IsDecreasingVecOn {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I} u := by
  have hU_conn := isConnected_pi_interval (n := n) hI_conv hI_ne
  rcases isRegularSolution_or_neg hg_lip hg0 hu hU_conn with hreg | hreg_neg
  · exact Or.inl (isIncreasingVecOn_of_isRegularSolution_of_nonnegOrthant
      hI_conv hg_lip hg_nonneg hg0 hreg)
  · right
    have hinc := isIncreasingVecOn_of_isRegularSolution_of_nonnegOrthant
      hI_conv hg_lip hg_nonneg hg0 hreg_neg
    intro x hx y hy hyx
    exact neg_lt_neg_iff.1 (hinc x hx y hy hyx)

/-- **Corollary 2 (`\label{COR2}`, `LI4.tex:384-399`, part 2 — level-set connectedness):**
On an open product-interval domain `U = {x | ∀ i, x i ∈ I}`, if `g : U → ℝ^n_+ \ {0}` is locally
Lipschitz and `u` is a normal solution on `U`, then every nonempty level set `{x ∈ U | u x = c}` is
connected. -/
theorem isConnected_levelSet_of_isNormalSolution_of_nonnegOrthant {n : ℕ}
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I} g)
    (hg_nonneg : ∀ x ∈ {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I}, g x ∈ nonnegOrthant n)
    (hg0 : ∀ x ∈ {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I}, g x ≠ 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsNormalSolution {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I} g
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I} u)
    {c : ℝ} (hc : c ∈ u '' {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I}) :
    IsConnected {x ∈ {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I} | u x = c} := by
  let U : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, x i ∈ I}
  have ⟨x_ref, hx_refU, _⟩ := hc
  have : NeZero n := hu.neZero_of_mem hx_refU
  have hI_ne : I.Nonempty := ⟨x_ref ⟨0, NeZero.pos n⟩, hx_refU _⟩
  have hU_conn : IsConnected U := isConnected_pi_interval hI_conv hI_ne
  suffices hreg_case : ∀ (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (c₀ : ℝ),
      IsRegularSolution U g U u₀ → c₀ ∈ u₀ '' U → IsConnected {x ∈ U | u₀ x = c₀} by
    rcases isRegularSolution_or_neg hg_lip hg0 hu hU_conn with hreg | hreg_neg
    · exact hreg_case u c hreg hc
    · have hset : {x ∈ U | u x = c} = {x ∈ U | (-u) x = -c} := by
        ext x; exact and_congr_right fun _ ↦ neg_inj.symm
      rw [hset]
      obtain ⟨x₀, hx₀, rfl⟩ := hc
      exact hreg_case (-u) (-u x₀) hreg_neg ⟨x₀, hx₀, rfl⟩
  intro u₀ c₀ hu₀ hc₀
  have hu₀_inc : IsIncreasingVecOn U u₀ :=
    isIncreasingVecOn_of_isRegularSolution_of_nonnegOrthant hI_conv hg_lip hg_nonneg hg0 hu₀
  obtain ⟨x₀, hx₀, hux₀⟩ := hc₀
  exact IsPathConnected.isConnected ⟨x₀, ⟨hx₀, hux₀⟩, fun y hy ↦
    exists_joinedIn_levelSet_of_isIncreasingVecOn hI_open hI_conv hu₀.1.continuousOn hu₀_inc
      hx₀ hy.1 hux₀ hy.2⟩

/-- Preconnectedness version of `isConnected_levelSet_of_isNormalSolution_of_nonnegOrthant` for
arbitrary `c : ℝ` (including empty level sets). -/
theorem isPreconnected_levelSet_of_isNormalSolution_of_nonnegOrthant {n : ℕ}
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I} g)
    (hg_nonneg : ∀ x ∈ {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I}, g x ∈ nonnegOrthant n)
    (hg0 : ∀ x ∈ {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I}, g x ≠ 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsNormalSolution {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I} g
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I} u)
    (c : ℝ) :
    IsPreconnected {x ∈ {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I} | u x = c} := by
  by_cases hc : c ∈ u '' {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I}
  · exact (isConnected_levelSet_of_isNormalSolution_of_nonnegOrthant
      hI_open hI_conv hg_lip hg_nonneg hg0 hu hc).isPreconnected
  · have hemp : {x ∈ {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I} | u x = c} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hx hux
      exact hc ⟨x, hx, hux⟩
    rw [hemp]
    exact isPreconnected_empty

/-- **Corollary 2 (`\label{COR2}`, `LI4.tex:384-399`, part 3 — regular solutions):**
Any two regular solutions `u₁, u₂` on an open product-interval domain `U = {x | ∀ i, x i ∈ I}` for
a locally Lipschitz `g : U → ℝ^n_+ \ {0}` are related by `u₂ = φ ∘ u₁` for a strictly increasing
function `φ`. -/
theorem isIncreasingTransformOn_of_isRegularSolution_of_nonnegOrthant {n : ℕ}
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I} g)
    (hg_nonneg : ∀ x ∈ {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I}, g x ∈ nonnegOrthant n)
    (hg0 : ∀ x ∈ {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I}, g x ≠ 0)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁ : IsRegularSolution {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I} g
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I} u₁)
    (hu₂ : IsRegularSolution {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I} g
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I} u₂) :
    IsIncreasingTransformOn {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I} u₁ u₂ :=
  isIncreasingTransformOn_of_isRegularSolution_of_isConnected_levelSets hg_lip hg0 hu₁ hu₂
    (fun _ hc ↦ isConnected_levelSet_of_isNormalSolution_of_nonnegOrthant
      hI_open hI_conv hg_lip hg_nonneg hg0 hu₁.1 hc)
    (fun _ hc ↦ isConnected_levelSet_of_isNormalSolution_of_nonnegOrthant
      hI_open hI_conv hg_lip hg_nonneg hg0 hu₂.1 hc)

/-- **Corollary 2 (`\label{COR2}`, `LI4.tex:384-399`, part 3 — normal solutions):**
Any two normal solutions `u₁, u₂` on an open product-interval domain `U = {x | ∀ i, x i ∈ I}` for a
locally Lipschitz `g : U → ℝ^n_+ \ {0}` are related by `u₂ = φ ∘ u₁` for a strictly monotone
(increasing or decreasing) function `φ`. -/
theorem isMonotoneTransformOn_of_isNormalSolution_of_nonnegOrthant {n : ℕ}
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I} g)
    (hg_nonneg : ∀ x ∈ {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I}, g x ∈ nonnegOrthant n)
    (hg0 : ∀ x ∈ {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I}, g x ≠ 0)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁ : IsNormalSolution {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I} g
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I} u₁)
    (hu₂ : IsNormalSolution {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I} g
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I} u₂) :
    IsMonotoneTransformOn {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I} u₁ u₂ :=
  isMonotoneTransformOn_of_isNormalSolution_of_isConnected_levelSets hg_lip hg0 hu₁ hu₂
    (isConnected_pi_interval hI_conv hI_ne)
    (fun _ hc ↦ isConnected_levelSet_of_isNormalSolution_of_nonnegOrthant
      hI_open hI_conv hg_lip hg_nonneg hg0 hu₁ hc)
    (fun _ hc ↦ isConnected_levelSet_of_isNormalSolution_of_nonnegOrthant
      hI_open hI_conv hg_lip hg_nonneg hg0 hu₂ hc)

end Corollary2

end TotalDiffEq

end Papers.arxiv_2512_24218
