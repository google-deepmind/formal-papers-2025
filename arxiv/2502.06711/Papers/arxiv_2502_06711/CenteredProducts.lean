module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Christophe Mourrat, "Operator
   $\ell^\infty \to \ell^\infty$ norm of products of random matrices", arXiv:2502.06711v2,
   https://arxiv.org/abs/2502.06711v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2502_06711.Defs

import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2502_06711.BilinearConcentration
import Papers.arxiv_2502_06711.GaussianApprox
import Papers.arxiv_2502_06711.ProductFluctuation
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Law of Large Numbers for Centered Random Matrix Products

This module proves the balanced multi-index law of large numbers in probability for the
$\ell^\infty \to \ell^\infty$ operator norm of a product $P = A^{(1)} \cdots A^{(p)}$ ($p \ge 2$) of
independent rectangular random matrices with independent and identically distributed centered
unit-variance entries, assuming finite absolute moments of order $4\alpha$ on the first $p - 1$
factors and finite absolute moment of order $2\alpha$ on the last factor ($\alpha > 1$).

Specifically, as $n_0 \asymp \cdots \asymp n_p \to \infty$,
$$n_p^{-1} (n_1 \cdots n_{p-1})^{-1 / 2} \|P\|_{\ell^\infty \to \ell^\infty}
  \xrightarrow{\mathrm{(prob.)}} \sqrt{\frac{2}{\pi}}.$$

We also construct an explicit standard Gaussian infinite-product probability space witnessing that
all hypotheses hold jointly for every $p \ge 2$ and $\alpha > 1$.

All results are proved in Lean under standard Lean axioms.

## Main declarations

* `tendstoInProbBalanced_centered_randomMatrixProd_opNorm`: balanced convergence in probability of
  $n_p^{-1} (n_1 \cdots n_{p-1})^{-1 / 2} \|A^{(1)} \cdots A^{(p)}\|_{\ell^\infty \to \ell^\infty}$
  to $\sqrt{2 / \pi}$ under $L^{4\alpha}$ moments on the first $p - 1$ factors and $L^{2\alpha}$
  moments on the last factor.
* `tendstoInProbBalanced_centered_randomMatrixProd_opNorm_of_forall_memLp_four_mul`: corollary when
  all $p$ factors have entries in $L^{4\alpha}$.
* `exists_gaussian_randomMatrixProd_witness`: intended-domain non-vacuity witness constructing an
  infinite product of standard Gaussian distributions on which all hypotheses and the balanced
  convergence in probability hold jointly for every $p \ge 2$ and $\alpha > 1$.

## Source correspondence

Formalizes `\label{t.centered}` and its proof in Section 3 (`\label{s.centered}`) of Jean-Christophe
Mourrat, *Operator $\ell^\infty \to \ell^\infty$ norm of products of random matrices*
(`arXiv:2502.06711`), `matrix_norms.tex` lines 259--269 and
1003--1087:

* Main centered-entries operator norm limit `\label{t.centered}` (lines 259--269, proved in lines
  1003--1087): `tendstoInProbBalanced_centered_randomMatrixProd_opNorm` and
  `tendstoInProbBalanced_centered_randomMatrixProd_opNorm_of_forall_memLp_four_mul`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2502_06711

/-! ### 1. Finite-Supremum, Square-Root, and Scaling Helpers -/

section AlgebraicHelpers

private lemma rpow_sub_one_mul_self {x : ℝ} (hx : 0 < x) (β : ℝ) :
    x ^ (β - 1) * x = x ^ β := by
  calc x ^ (β - 1) * x = x ^ (β - 1) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = x ^ β := by rw [← Real.rpow_add hx]; ring_nf

private lemma self_mul_rpow {x : ℝ} (hx : 0 < x) (γ : ℝ) :
    x * x ^ γ = x ^ (1 + γ) := by
  calc x * x ^ γ = x ^ (1 : ℝ) * x ^ γ := by rw [Real.rpow_one]
    _ = x ^ (1 + γ) := (Real.rpow_add hx 1 γ).symm

private lemma measureReal_biUnion_finset_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (E : ι → Set Ω) :
    μ.real (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, μ.real (E i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hunion : (⋃ i ∈ insert a s, E i) = E a ∪ ⋃ i ∈ s, E i := by ext; simp
    rw [hunion, Finset.sum_insert ha]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)

private lemma measureReal_iUnion_fintype_le' {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} (E : ι → Set Ω) :
    μ.real (⋃ i, E i) ≤ ∑ i, μ.real (E i) := by
  simpa using measureReal_biUnion_finset_le (μ := μ) Finset.univ E

private lemma mul_sup'_eq_of_nonneg {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {c : ℝ}
    (hc : 0 ≤ c) (f : ι → ℝ) :
    c * s.sup' hs f = s.sup' hs (fun i ↦ c * f i) := by
  refine le_antisymm ?_ (Finset.sup'_le hs _ fun i hi ↦
    mul_le_mul_of_nonneg_left (Finset.le_sup' f hi) hc)
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup' hs f
  rw [hmax]
  exact Finset.le_sup' (fun i ↦ c * f i) hi₀

private lemma abs_sup'_sub_sup'_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f g : ι → ℝ) :
    |s.sup' hs f - s.sup' hs g| ≤ s.sup' hs (fun i ↦ |f i - g i|) := by
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add']
    refine Finset.sup'_le hs _ fun i hi ↦ ?_
    have h1 : f i ≤ g i + |f i - g i| := by linarith [le_abs_self (f i - g i)]
    exact h1.trans (add_le_add (Finset.le_sup' g hi)
      (Finset.le_sup' (fun j ↦ |f j - g j|) hi))
  · rw [sub_le_iff_le_add']
    refine Finset.sup'_le hs _ fun i hi ↦ ?_
    have h1 : g i ≤ f i + |f i - g i| := by linarith [neg_le_abs (f i - g i)]
    exact h1.trans (add_le_add (Finset.le_sup' f hi)
      (Finset.le_sup' (fun j ↦ |f j - g j|) hi))

private lemma rpow_sup'_abs_le_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (r : ℝ)
    (f : ι → ℝ) :
    (s.sup' hs (fun i ↦ |f i|)) ^ r ≤ ∑ i ∈ s, |f i| ^ r := by
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup' hs (fun i ↦ |f i|)
  rw [hmax]
  exact Finset.single_le_sum (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) r) hi₀

private lemma exists_le_abs_sub_of_le_abs_sup'_sub {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → ℝ) {L ε : ℝ} (h : ε ≤ |s.sup' hs f - L|) :
    ∃ i ∈ s, ε ≤ |f i - L| := by
  by_contra! hlt
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup' hs f
  have ⟨i₁, hi₁⟩ := hs
  have h_up : s.sup' hs f - L < ε := by
    rw [hmax]
    exact (le_abs_self _).trans_lt (hlt i₀ hi₀)
  have h_lo : -(s.sup' hs f - L) < ε := by
    have hle : f i₁ ≤ s.sup' hs f := Finset.le_sup' f hi₁
    have h2 : -(f i₁ - L) < ε := (neg_le_abs (f i₁ - L)).trans_lt (hlt i₁ hi₁)
    linarith
  have habs : |s.sup' hs f - L| < ε := abs_lt.mpr ⟨by linarith, h_up⟩
  linarith

private lemma aemeasurable_finset_sup' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (hs : s.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    AEMeasurable (fun ω ↦ s.sup' hs (fun i ↦ f i ω)) μ := by
  classical
  induction s using Finset.induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · have heq : ∀ ω, (insert a (∅ : Finset ι)).sup' hs (fun i ↦ f i ω) = f a ω := fun ω ↦
        le_antisymm
          (Finset.sup'_le hs _ fun i hi ↦ by
            simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hi
            rw [hi])
          (Finset.le_sup' (fun i ↦ f i ω) (Finset.mem_insert_self a ∅))
      simp_rw [heq]
      exact hf a (Finset.mem_insert_self a ∅)
    · have heq : ∀ ω, (insert a t).sup' hs (fun i ↦ f i ω) =
          max (f a ω) (t.sup' ht (fun i ↦ f i ω)) := fun ω ↦
        le_antisymm
          (Finset.sup'_le hs _ fun i hi ↦ by
            rcases Finset.mem_insert.mp hi with rfl | hit
            · exact le_max_left _ _
            · exact le_max_of_le_right (Finset.le_sup' (fun j ↦ f j ω) hit))
          (max_le (Finset.le_sup' (fun j ↦ f j ω) (Finset.mem_insert_self a t))
            (Finset.sup'_le ht _ fun i hit ↦
              Finset.le_sup' (fun j ↦ f j ω) (Finset.mem_insert_of_mem hit)))
      simp_rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).sup
        (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma abs_sqrt_sub_one_le {u : ℝ} (hu : 0 ≤ u) :
    |Real.sqrt u - 1| ≤ |u - 1| := by
  have hprod : (Real.sqrt u - 1) * (Real.sqrt u + 1) = u - 1 := by
    calc (Real.sqrt u - 1) * (Real.sqrt u + 1) = Real.sqrt u ^ 2 - 1 := by ring
      _ = u - 1 := by rw [Real.sq_sqrt hu]
  have hge1 : 1 ≤ |Real.sqrt u + 1| := by
    rw [abs_of_nonneg (by positivity : 0 ≤ Real.sqrt u + 1)]
    linarith [Real.sqrt_nonneg u]
  calc |Real.sqrt u - 1| = |Real.sqrt u - 1| * 1 := (mul_one _).symm
    _ ≤ |Real.sqrt u - 1| * |Real.sqrt u + 1| := mul_le_mul_of_nonneg_left hge1 (abs_nonneg _)
    _ = |u - 1| := by rw [← abs_mul, hprod]

private lemma dim_rpow_neg_le_of_balanced {C₁ a b β : ℝ} (hC₁ : 1 ≤ C₁) (hb : 0 < b)
    (hbal : b ≤ C₁ * a) (hβ : 0 ≤ β) :
    a ^ (-β) ≤ C₁ ^ β * b ^ (-β) := by
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans_le hC₁
  have hle : C₁⁻¹ * b ≤ a := (inv_mul_le_iff₀ hC₁_pos).mpr hbal
  calc a ^ (-β) ≤ (C₁⁻¹ * b) ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hle (neg_nonpos.mpr hβ)
    _ = (C₁⁻¹) ^ (-β) * b ^ (-β) := Real.mul_rpow (inv_nonneg.mpr hC₁_pos.le) hb.le
    _ = C₁ ^ β * b ^ (-β) := by
        rw [Real.inv_rpow hC₁_pos.le, Real.rpow_neg hC₁_pos.le, inv_inv]

private lemma prod_dim_rpow_neg_le_of_balanced {k : ℕ} {dims : Fin (k + 2) → ℕ} {C₁ β : ℝ}
    (hC₁ : 1 ≤ C₁) (hdims : ∀ s, 1 ≤ dims s)
    (hbal : ∀ s s', (dims s : ℝ) ≤ C₁ * (dims s' : ℝ)) (hβ : 0 ≤ β) :
    (∏ r : Fin k, (dims ⟨r.1 + 1, by omega⟩ : ℝ)) ^ (-β) ≤
      C₁ ^ ((k : ℝ) * β) * (dims ⟨0, Nat.zero_lt_succ (k + 1)⟩ : ℝ) ^ (-((k : ℝ) * β)) := by
  set n₀ : ℝ := (dims ⟨0, Nat.zero_lt_succ (k + 1)⟩ : ℝ)
  have hn₀ : 0 < n₀ := Nat.cast_pos.mpr (hdims ⟨0, Nat.zero_lt_succ (k + 1)⟩)
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans_le hC₁
  have hfac : ∀ r : Fin k, C₁⁻¹ * n₀ ≤ (dims ⟨r.1 + 1, by omega⟩ : ℝ) := fun r ↦
    (inv_mul_le_iff₀ hC₁_pos).mpr (hbal ⟨0, Nat.zero_lt_succ (k + 1)⟩ ⟨r.1 + 1, by omega⟩)
  have hprod_le : (C₁⁻¹ * n₀) ^ k ≤ ∏ r : Fin k, (dims ⟨r.1 + 1, by omega⟩ : ℝ) := by
    calc (C₁⁻¹ * n₀) ^ k = ∏ _r : Fin k, (C₁⁻¹ * n₀) := by simp
      _ ≤ ∏ r : Fin k, (dims ⟨r.1 + 1, by omega⟩ : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (inv_nonneg.mpr hC₁_pos.le) hn₀.le)
          (fun r _ ↦ hfac r)
  calc (∏ r : Fin k, (dims ⟨r.1 + 1, by omega⟩ : ℝ)) ^ (-β)
      ≤ ((C₁⁻¹ * n₀) ^ k) ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hprod_le (neg_nonpos.mpr hβ)
    _ = (C₁⁻¹ * n₀) ^ (-((k : ℝ) * β)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_neg]
    _ = (C₁⁻¹) ^ (-((k : ℝ) * β)) * n₀ ^ (-((k : ℝ) * β)) :=
        Real.mul_rpow (inv_nonneg.mpr hC₁_pos.le) hn₀.le
    _ = C₁ ^ ((k : ℝ) * β) * n₀ ^ (-((k : ℝ) * β)) := by
        rw [Real.inv_rpow hC₁_pos.le, Real.rpow_neg hC₁_pos.le, inv_inv]

end AlgebraicHelpers

/-! ### 2. Conditional Row Expectation and Step 1 (Row Concentration Conditional on $P'$) -/

section ConditionalRowConcentration

private def rowCondAbsMean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (m : ℕ)
    (B₀ : ℕ → Ω → ℝ) (v : Fin m → ℝ) : ℝ :=
  ∫ ω, |∑ j : Fin m, v j * B₀ j.1 ω| ∂μ

private lemma continuous_rowCondAbsMean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (m : ℕ)
    {B₀ : ℕ → Ω → ℝ} (hint : ∀ j : Fin m, Integrable (B₀ j.1) μ) :
    Continuous (rowCondAbsMean μ m B₀) := by
  let L : ℝ := ∑ j : Fin m, ∫ ω, |B₀ j.1 ω| ∂μ
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun j _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
  suffices LipschitzWith (Real.toNNReal L) (rowCondAbsMean μ m B₀) from this.continuous
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L hL_nn]
  have hu_int : Integrable (fun ω ↦ |∑ j : Fin m, u j * B₀ j.1 ω|) μ :=
    (integrable_finsetSum Finset.univ fun j _ ↦ (hint j).const_mul (u j)).norm
  have hv_int : Integrable (fun ω ↦ |∑ j : Fin m, v j * B₀ j.1 ω|) μ :=
    (integrable_finsetSum Finset.univ fun j _ ↦ (hint j).const_mul (v j)).norm
  have hB_abs : ∀ j : Fin m, Integrable (fun ω ↦ |B₀ j.1 ω|) μ := fun j ↦ (hint j).norm
  have hdom_int : Integrable (fun ω ↦ ∑ j : Fin m, ‖u - v‖ * |B₀ j.1 ω|) μ :=
    integrable_finsetSum Finset.univ fun j _ ↦ (hB_abs j).const_mul ‖u - v‖
  calc |rowCondAbsMean μ m B₀ u - rowCondAbsMean μ m B₀ v|
      = |∫ ω, (|∑ j : Fin m, u j * B₀ j.1 ω| - |∑ j : Fin m, v j * B₀ j.1 ω|) ∂μ| := by
          dsimp only [rowCondAbsMean]; rw [← integral_sub hu_int hv_int]
    _ ≤ ∫ ω, |(|∑ j : Fin m, u j * B₀ j.1 ω|) - (|∑ j : Fin m, v j * B₀ j.1 ω|)| ∂μ :=
          abs_integral_le_integral_abs
    _ ≤ ∫ ω, (∑ j : Fin m, ‖u - v‖ * |B₀ j.1 ω|) ∂μ := by
          refine integral_mono (hu_int.sub hv_int).norm hdom_int fun ω ↦ ?_
          have hsub : (∑ j : Fin m, u j * B₀ j.1 ω) - ∑ j : Fin m, v j * B₀ j.1 ω =
              ∑ j : Fin m, (u j - v j) * B₀ j.1 ω := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
          rw [hsub]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (norm_le_pi_norm (u - v) j) (abs_nonneg _)
    _ = L * ‖u - v‖ := by
          rw [integral_finsetSum Finset.univ fun j _ ↦ (hB_abs j).const_mul ‖u - v‖]
          dsimp only [L]; simp_rw [integral_const_mul, ← Finset.mul_sum, mul_comm]

private lemma integral_abs_col_eq_rowCondAbsMean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} {B : ℕ → ℕ → Ω → ℝ}
    (hcol_indep : ∀ k : ℕ, iIndepFun (fun j : Fin m ↦ B j.1 k) μ)
    (hiid : ∀ j k, IdentDistrib (B j k) (B 0 0) μ μ) (v : Fin m → ℝ) (k : ℕ) :
    ∫ ω, |∑ j : Fin m, v j * B j.1 k ω| ∂μ = rowCondAbsMean μ m (fun j ↦ B j 0) v := by
  let ν : Fin m → Measure ℝ := fun _ ↦ μ.map (B 0 0)
  let g : (Fin m → ℝ) → ℝ := fun x ↦ |∑ j : Fin m, v j * x j|
  have hg_meas : Measurable g := continuous_abs.measurable.comp
    (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j))
  have hcol_eq : ∀ c : ℕ, ∫ ω, |∑ j : Fin m, v j * B j.1 c ω| ∂μ = ∫ x, g x ∂Measure.pi ν := by
    intro c
    have hB_ae : ∀ j : Fin m, AEMeasurable (B j.1 c) μ := fun j ↦ (hiid j.1 c).aemeasurable_fst
    have hpi : μ.map (fun ω (j : Fin m) ↦ B j.1 c ω) = Measure.pi ν := by
      rw [(hcol_indep c).map_fun_eq_pi_map hB_ae]
      congr 1; funext j; exact (hiid j.1 c).map_eq
    rw [← hpi, integral_map (AEMeasurable.of_eval hB_ae) hg_meas.aestronglyMeasurable]
  exact (hcol_eq k).trans (hcol_eq 0).symm

private lemma cond_row_sum_abs_rpow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ : 1 ≤ β) {B : ℕ → ℕ → Ω → ℝ}
    (hindep_unc : iIndepFun (Function.uncurry fun (j : Fin m) (k : Fin n) ↦ B j.1 k.1) μ)
    (hcol_indep : ∀ k : ℕ, iIndepFun (fun j : Fin m ↦ B j.1 k) μ)
    (hiid : ∀ j k, IdentDistrib (B j k) (B 0 0) μ μ)
    (hmean0 : ∫ ω, B 0 0 ω ∂μ = 0)
    (hmom0 : MemLp (B 0 0) (ENNReal.ofReal (2 * β)) μ) (v : Fin m → ℝ) :
    let X : Ω → ℝ := fun ω ↦ ∑ k : Fin n, |∑ j : Fin m, v j * B j.1 k.1 ω|
    Integrable (fun ω ↦ |X ω - (n : ℝ) * rowCondAbsMean μ m (fun j ↦ B j 0) v| ^ (2 * β)) μ ∧
      ∫ ω, |X ω - (n : ℝ) * rowCondAbsMean μ m (fun j ↦ B j 0) v| ^ (2 * β) ∂μ ≤
        (84 * β) ^ β * (m : ℝ) ^ (β - 1) * (n : ℝ) ^ β *
          (∑ j : Fin m, |v j| ^ (2 * β)) * ∫ ω, |B 0 0 ω| ^ (2 * β) ∂μ := by
  intro X
  have h2β_pos : 0 < 2 * β := by linarith
  have h1le_2β : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * β) := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hB_Lp : ∀ (j : Fin m) (k : Fin n), MemLp (B j.1 k.1) (ENNReal.ofReal (2 * β)) μ :=
    fun j k ↦ (hiid j.1 k.1).symm.memLp_snd hmom0
  have hcol_Lp : ∀ k : Fin n,
      MemLp (fun ω ↦ |∑ j : Fin m, v j * B j.1 k.1 ω|) (ENNReal.ofReal (2 * β)) μ :=
    fun k ↦ (memLp_finsetSum Finset.univ fun j _ ↦ (hB_Lp j k).const_mul (v j)).abs
  have hX_Lp : MemLp X (ENNReal.ofReal (2 * β)) μ := memLp_finsetSum Finset.univ fun k _ ↦ hcol_Lp k
  have hX_mean : ∫ ω, X ω ∂μ = (n : ℝ) * rowCondAbsMean μ m (fun j ↦ B j 0) v := by
    dsimp only [X]
    rw [integral_finsetSum Finset.univ fun k _ ↦ (hcol_Lp k).integrable h1le_2β]
    simp_rw [integral_abs_col_eq_rowCondAbsMean hcol_indep hiid v]; simp
  refine ⟨integrable_abs_rpow_of_memLp h2β_pos (hX_Lp.sub (memLp_const _)), ?_⟩
  rw [← hX_mean]
  have hconc := integral_abs_sum_abs_linear_sub_mean_rpow_le hβ
    (fun (j : Fin m) (_ : Fin n) ↦ v j) (fun j k ↦ B j.1 k.1) hindep_unc hB_Lp
  have hB_mean : ∀ (j : Fin m) (k : Fin n), ∫ ω', B j.1 k.1 ω' ∂μ = 0 :=
    fun j k ↦ (hiid j.1 k.1).integral_eq.trans hmean0
  simp_rw [hB_mean, sub_zero] at hconc
  have hB_rpow_int : ∀ (j : Fin m) (k : Fin n),
      Integrable (fun ω ↦ |v j| ^ (2 * β) * |B j.1 k.1 ω| ^ (2 * β)) μ :=
    fun j k ↦ (integrable_abs_rpow_of_memLp h2β_pos (hB_Lp j k)).const_mul _
  have hdom_int : Integrable (fun ω ↦ (m * n : ℝ) ^ (β - 1) *
      ∑ p : Fin m × Fin n, |v p.1| ^ (2 * β) * |B p.1.1 p.2.1 ω| ^ (2 * β)) μ :=
    (integrable_finsetSum Finset.univ fun p _ ↦ hB_rpow_int p.1 p.2).const_mul _
  have hquad_meas : AEStronglyMeasurable
      (fun ω ↦ (∑ j : Fin m, ∑ k : Fin n, (v j) ^ 2 * (B j.1 k.1 ω) ^ 2) ^ β) μ :=
    ((continuous_rpow_const (by positivity)).measurable.comp_aemeasurable
      (Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
        Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
          aemeasurable_const.mul ((hB_Lp j k).aemeasurable.pow_const 2))).aestronglyMeasurable
  have hpw : ∀ ω : Ω, (∑ j : Fin m, ∑ k : Fin n, (v j) ^ 2 * (B j.1 k.1 ω) ^ 2) ^ β ≤
      (m * n : ℝ) ^ (β - 1) *
        ∑ p : Fin m × Fin n, |v p.1| ^ (2 * β) * |B p.1.1 p.2.1 ω| ^ (2 * β) := fun ω ↦ by
    rw [← Fintype.sum_prod_type']
    have h1 := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
      (Finset.univ : Finset (Fin m × Fin n)) hβ
      (f := fun p : Fin m × Fin n ↦ (v p.1) ^ 2 * (B p.1.1 p.2.1 ω) ^ 2)
      (fun p _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at h1
    refine h1.trans_eq (congrArg _ (Finset.sum_congr rfl fun p _ ↦ ?_))
    rw [Real.mul_rpow (sq_nonneg _) (sq_nonneg _), ← sq_abs (v p.1), ← sq_abs (B p.1.1 p.2.1 ω),
      ← Real.rpow_natCast |v p.1| 2, ← Real.rpow_natCast |B p.1.1 p.2.1 ω| 2,
      ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _)]
    norm_num
  have hquad_int : Integrable
      (fun ω ↦ (∑ j : Fin m, ∑ k : Fin n, (v j) ^ 2 * (B j.1 k.1 ω) ^ 2) ^ β) μ :=
    hdom_int.mono' hquad_meas (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) β)]
      exact hpw ω)
  have hint_le : ∫ ω, (∑ j : Fin m, ∑ k : Fin n, (v j) ^ 2 * (B j.1 k.1 ω) ^ 2) ^ β ∂μ ≤
      (m : ℝ) ^ (β - 1) * (n : ℝ) ^ β *
        (∑ j : Fin m, |v j| ^ (2 * β)) * ∫ ω, |B 0 0 ω| ^ (2 * β) ∂μ := by
    calc ∫ ω, (∑ j : Fin m, ∑ k : Fin n, (v j) ^ 2 * (B j.1 k.1 ω) ^ 2) ^ β ∂μ
        ≤ (m * n : ℝ) ^ (β - 1) *
            ∑ p : Fin m × Fin n, |v p.1| ^ (2 * β) * ∫ ω, |B p.1.1 p.2.1 ω| ^ (2 * β) ∂μ := by
          refine (integral_mono hquad_int hdom_int hpw).trans_eq ?_
          rw [integral_const_mul, integral_finsetSum Finset.univ fun p _ ↦ hB_rpow_int p.1 p.2]
          exact congrArg _ (Finset.sum_congr rfl fun p _ ↦ integral_const_mul _ _)
      _ = (m * n : ℝ) ^ (β - 1) *
            ((n : ℝ) * (∑ j : Fin m, |v j| ^ (2 * β)) * ∫ ω, |B 0 0 ω| ^ (2 * β) ∂μ) := by
          congr 1
          simp_rw [identDistrib_integral_abs_rpow (hiid _ _) (2 * β)]
          rw [Fintype.sum_prod_type]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.sum_mul, ← Finset.mul_sum]; ring
      _ = (m : ℝ) ^ (β - 1) * (n : ℝ) ^ β *
            (∑ j : Fin m, |v j| ^ (2 * β)) * ∫ ω, |B 0 0 ω| ^ (2 * β) ∂μ := by
          rw [Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n),
            show ((m : ℝ) ^ (β - 1) * (n : ℝ) ^ (β - 1)) *
                ((n : ℝ) * (∑ j : Fin m, |v j| ^ (2 * β)) * ∫ ω, |B 0 0 ω| ^ (2 * β) ∂μ) =
              (m : ℝ) ^ (β - 1) * ((n : ℝ) ^ (β - 1) * (n : ℝ)) *
                (∑ j : Fin m, |v j| ^ (2 * β)) * ∫ ω, |B 0 0 ω| ^ (2 * β) ∂μ by ring,
            rpow_sub_one_mul_self (Nat.cast_pos.mpr hn) β]
  exact hconc.trans ((mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq (by ring))

private def reducedCondOp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {q : ℕ}
    (A : Fin (q + 2) → ℕ → ℕ → Ω → ℝ) (dims : Fin (q + 3) → ℕ) (ω : Ω) : ℝ :=
  if h0 : 1 ≤ dims ⟨0, Nat.zero_lt_succ (q + 2)⟩ then
    (∏ r : Fin (q + 1), (dims ⟨r.1 + 1, by omega⟩ : ℝ)) ^ (-(1 / 2 : ℝ)) *
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h0⟩⟩)
        (fun i : Fin (dims ⟨0, Nat.zero_lt_succ (q + 2)⟩) ↦
          rowCondAbsMean μ (dims ⟨q + 1, Nat.lt_succ_of_lt (Nat.lt_succ_self (q + 1))⟩)
            (fun j ↦ A ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ j 0)
            (randomMatrixProd (prefixArray A) (prefixDims dims) ω i))
  else 0

private lemma reducedCondOp_eq_of_pos {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {q : ℕ}
    (A : Fin (q + 2) → ℕ → ℕ → Ω → ℝ) {dims : Fin (q + 3) → ℕ}
    (hn₀ : 1 ≤ dims ⟨0, Nat.zero_lt_succ (q + 2)⟩) (ω : Ω) :
    reducedCondOp μ A dims ω =
      (∏ r : Fin (q + 1), (dims ⟨r.1 + 1, by omega⟩ : ℝ)) ^ (-(1 / 2 : ℝ)) *
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn₀⟩⟩)
          (fun i : Fin (dims ⟨0, Nat.zero_lt_succ (q + 2)⟩) ↦
            rowCondAbsMean μ (dims ⟨q + 1, Nat.lt_succ_of_lt (Nat.lt_succ_self (q + 1))⟩)
              (fun j ↦ A ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ j 0)
              (randomMatrixProd (prefixArray A) (prefixDims dims) ω i)) := by
  dsimp only [reducedCondOp]
  split_ifs with h0
  · rfl
  · exact (h0 hn₀).elim

private lemma row_product_sub_cond_rpow_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : ℕ} {β : ℝ} (hβ : 1 ≤ β) {C_ent : ℝ}
    {A : Fin (q + 2) → ℕ → ℕ → Ω → ℝ} {dims : Fin (q + 3) → ℕ}
    (hn_prev : 1 ≤ dims ⟨q + 1, Nat.lt_succ_of_lt (Nat.lt_succ_self (q + 1))⟩)
    (hn_last : 1 ≤ dims ⟨q + 2, Nat.lt_succ_self (q + 2)⟩)
    (hindep : iIndepFun (fun u : Fin (q + 2) × ℕ × ℕ ↦ A u.1 u.2.1 u.2.2) μ)
    (hiid : ∀ r i j, IdentDistrib (A r i j) (A r 0 0) μ μ)
    (hmean : ∀ r, ∫ ω, A r 0 0 ω ∂μ = 0)
    (hmom_last : MemLp (A ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ 0 0) (ENNReal.ofReal (2 * β)) μ)
    (hP'_entry : ∀ (i : Fin (dims ⟨0, Nat.zero_lt_succ (q + 2)⟩))
      (j : Fin (dims ⟨q + 1, Nat.lt_succ_of_lt (Nat.lt_succ_self (q + 1))⟩)),
      MemLp (fun ω ↦ randomMatrixProd (prefixArray A) (prefixDims dims) ω i j)
        (ENNReal.ofReal (2 * β)) μ ∧
      ∫ ω, |randomMatrixProd (prefixArray A) (prefixDims dims) ω i j| ^ (2 * β) ∂μ ≤
        C_ent * (∏ r : Fin q, (prefixDims dims ⟨r.1 + 1, by omega⟩ : ℝ)) ^ (max β 1) *
          ∏ r : Fin (q + 1), ∫ ω, |prefixArray A r 0 0 ω| ^ (2 * β) ∂μ)
    (i : Fin (dims ⟨0, Nat.zero_lt_succ (q + 2)⟩)) :
    let r_last : Fin (q + 2) := ⟨q + 1, Nat.lt_succ_self (q + 1)⟩
    let n_prev : ℕ := dims ⟨q + 1, Nat.lt_succ_of_lt (Nat.lt_succ_self (q + 1))⟩
    let n_last : ℕ := dims ⟨q + 2, Nat.lt_succ_self (q + 2)⟩
    let P' := randomMatrixProd (prefixArray A) (prefixDims dims)
    let B_mat := lastSliceMat A dims
    let D : ℝ := ∏ r : Fin (q + 1), (dims ⟨r.1 + 1, by omega⟩ : ℝ)
    let M_init : ℝ := ∏ r : Fin (q + 1), ∫ ω, |prefixArray A r 0 0 ω| ^ (2 * β) ∂μ
    let M_last : ℝ := ∫ ω, |A r_last 0 0 ω| ^ (2 * β) ∂μ
    Integrable (fun ω ↦
      |(∑ k : Fin n_last, |(P' ω * B_mat ω) i k|) -
        (n_last : ℝ) * rowCondAbsMean μ n_prev (fun j ↦ A r_last j 0) (P' ω i)| ^ (2 * β)) μ ∧
    ∫ ω, |(∑ k : Fin n_last, |(P' ω * B_mat ω) i k|) -
        (n_last : ℝ) * rowCondAbsMean μ n_prev (fun j ↦ A r_last j 0) (P' ω i)| ^ (2 * β) ∂μ ≤
      (84 * β) ^ β * C_ent * M_init * M_last * (n_last : ℝ) ^ β * D ^ β := by
  intro r_last n_prev n_last P' B_mat D M_init M_last
  let n₀ : ℕ := dims ⟨0, Nat.zero_lt_succ (q + 2)⟩
  let D' : ℝ := ∏ r : Fin q, (prefixDims dims ⟨r.1 + 1, by omega⟩ : ℝ)
  have hD_eq : D = D' * (n_prev : ℝ) :=
    Fin.prod_univ_castSucc fun r : Fin (q + 1) ↦ (dims ⟨r.1 + 1, by omega⟩ : ℝ)
  have hD'_nn : 0 ≤ D' := Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have h2β_pos : 0 < 2 * β := by linarith
  have h1le_2β : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * β) := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hA_ae : ∀ r a b, AEMeasurable (A r a b) μ := fun r a b ↦ (hiid r a b).aemeasurable_fst
  have hmRow_cont : Continuous (rowCondAbsMean μ n_prev (fun j ↦ A r_last j 0)) :=
    continuous_rowCondAbsMean n_prev fun j ↦
      ((hiid r_last j.1 0).symm.memLp_snd hmom_last).integrable h1le_2β
  let F : Matrix (Fin n₀) (Fin n_prev) ℝ → Matrix (Fin n_prev) (Fin n_last) ℝ → ℝ :=
    fun M N ↦ |(∑ k : Fin n_last, |∑ j : Fin n_prev, M i j * N j k|) -
      (n_last : ℝ) * rowCondAbsMean μ n_prev (fun j ↦ A r_last j 0) (M i)| ^ (2 * β)
  let G : Matrix (Fin n₀) (Fin n_prev) ℝ → ℝ :=
    fun M ↦ (84 * β) ^ β * (n_prev : ℝ) ^ (β - 1) * (n_last : ℝ) ^ β *
      (∑ j : Fin n_prev, |M i j| ^ (2 * β)) * M_last
  have hF_meas : Measurable (Function.uncurry F) := by
    let Z := Matrix (Fin n₀) (Fin n_prev) ℝ × Matrix (Fin n_prev) (Fin n_last) ℝ
    have hMij : ∀ j : Fin n_prev, Measurable (fun z : Z ↦ z.1 i j) :=
      fun _ ↦ measurable_fst.eval_matrix
    have hNjk : ∀ (j : Fin n_prev) (k : Fin n_last), Measurable (fun z : Z ↦ z.2 j k) :=
      fun _ _ ↦ measurable_snd.eval_matrix
    have hMi : Measurable (fun z : Z ↦ z.1 i) := measurable_pi_iff.mpr hMij
    have h1 : Measurable (fun z : Z ↦ ∑ k : Fin n_last, |∑ j : Fin n_prev, z.1 i j * z.2 j k|) :=
      Finset.measurable_sum Finset.univ fun k _ ↦ continuous_abs.measurable.comp
        (Finset.measurable_sum Finset.univ fun j _ ↦ (hMij j).mul (hNjk j k))
    have h2 : Measurable (fun z : Z ↦
        (n_last : ℝ) * rowCondAbsMean μ n_prev (fun j ↦ A r_last j 0) (z.1 i)) :=
      measurable_const.mul (hmRow_cont.measurable.comp hMi)
    exact (measurable_abs_rpow (2 * β)).comp (h1.sub h2)
  have hG_int : Integrable (fun ω ↦ G (P' ω)) μ :=
    ((integrable_finsetSum Finset.univ fun j _ ↦
      integrable_abs_rpow_of_memLp h2β_pos (hP'_entry i j).1).const_mul _).mul_const _
  have hcond : ∀ M, Integrable (fun ω ↦ F M (B_mat ω)) μ ∧ ∫ ω, F M (B_mat ω) ∂μ ≤ G M :=
    fun M ↦ cond_row_sum_abs_rpow_le hn_last hβ (iIndepFun_slice_uncurry hindep r_last)
      (fun c ↦ iIndepFun_slice_col hindep r_last c)
      (fun a b ↦ hiid r_last a b) (hmean r_last) hmom_last (M i)
  obtain ⟨hFG_int, hFG_le⟩ := indepFun_integral_le_of_cond
    (indepFun_randomMatrixProd_init_last dims hindep hA_ae)
    (aemeasurable_randomMatrixProd _ fun r a b ↦ hA_ae ⟨r.1, Nat.lt_succ_of_lt r.2⟩ a b)
    (aemeasurable_matrix_of fun a b ↦ hA_ae r_last a b)
    hF_meas (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hG_int
    (fun M ↦ (hcond M).1) (fun M ↦ (hcond M).2)
  simp only [F, Matrix.mul_apply] at hFG_int hFG_le ⊢
  refine ⟨hFG_int, hFG_le.trans ?_⟩
  have hsum_P' : ∫ ω, (∑ j : Fin n_prev, |P' ω i j| ^ (2 * β)) ∂μ ≤
      (n_prev : ℝ) * (C_ent * D' ^ β * M_init) := by
    rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_abs_rpow_of_memLp h2β_pos (hP'_entry i j).1]
    refine (Finset.sum_le_sum fun j _ ↦ (hP'_entry i j).2).trans_eq ?_
    rw [max_eq_left hβ]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  dsimp only [G]
  rw [integral_mul_const, integral_const_mul]
  calc ((84 * β) ^ β * (n_prev : ℝ) ^ (β - 1) * (n_last : ℝ) ^ β *
          ∫ ω, ∑ j : Fin n_prev, |P' ω i j| ^ (2 * β) ∂μ) * M_last
      ≤ ((84 * β) ^ β * (n_prev : ℝ) ^ (β - 1) * (n_last : ℝ) ^ β *
          ((n_prev : ℝ) * (C_ent * D' ^ β * M_init))) * M_last :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_P' (by positivity))
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    _ = (84 * β) ^ β * C_ent * M_init * M_last * (n_last : ℝ) ^ β *
          (((n_prev : ℝ) ^ (β - 1) * (n_prev : ℝ)) * D' ^ β) := by ring
    _ = (84 * β) ^ β * C_ent * M_init * M_last * (n_last : ℝ) ^ β * D ^ β := by
        rw [rpow_sub_one_mul_self (Nat.cast_pos.mpr hn_prev) β, mul_comm ((n_prev : ℝ) ^ β),
          ← Real.mul_rpow hD'_nn (Nat.cast_nonneg _), ← hD_eq]

private lemma tendstoInProbBalanced_opNorm_sub_reducedCondOp
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : ℕ} {β : ℝ} (hβ₁ : 1 < β)
    {A : Fin (q + 2) → ℕ → ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun u : Fin (q + 2) × ℕ × ℕ ↦ A u.1 u.2.1 u.2.2) μ)
    (hiid : ∀ r i j, IdentDistrib (A r i j) (A r 0 0) μ μ)
    (hmean : ∀ r, ∫ ω, A r 0 0 ω ∂μ = 0)
    (hmom_init : ∀ r : Fin (q + 1),
      MemLp (prefixArray A r 0 0) (ENNReal.ofReal (2 * β)) μ)
    (hmom_last : MemLp (A ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ 0 0) (ENNReal.ofReal (2 * β)) μ) :
    TendstoInProbBalanced μ
      (fun (dims : Fin (q + 3) → ℕ) ω ↦
        (dims ⟨q + 2, Nat.lt_succ_self (q + 2)⟩ : ℝ)⁻¹ *
          (∏ r : Fin (q + 1), (dims ⟨r.1 + 1, by omega⟩ : ℝ)) ^ (-(1 / 2 : ℝ)) *
          ‖randomMatrixProd A dims ω‖ -
        reducedCondOp μ A dims ω)
      (fun _ ↦ 0) := by
  have hβ_ge1 : 1 ≤ β := hβ₁.le
  have h2β_pos : 0 < 2 * β := by linarith
  have h1le_2β : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * β) := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨C_ent, hCent0, hC_ent⟩ :=
    exists_const_moment_randomMatrixProd_entry (p := q + 1) (Nat.succ_pos q) (α := β) (by linarith)
  let r_last : Fin (q + 2) := ⟨q + 1, Nat.lt_succ_self (q + 1)⟩
  let A' := prefixArray A
  let M_init : ℝ := ∏ r : Fin (q + 1), ∫ ω, |A' r 0 0 ω| ^ (2 * β) ∂μ
  let M_last : ℝ := ∫ ω, |A r_last 0 0 ω| ^ (2 * β) ∂μ
  have hA_ae : ∀ r a b, AEMeasurable (A r a b) μ := fun r a b ↦ (hiid r a b).aemeasurable_fst
  refine tendstoInProbBalanced_zero_of_rpow_bound
    (q₀ := ⟨0, Nat.zero_lt_succ (q + 2)⟩) h2β_pos (sub_pos.mpr hβ₁) fun C₀ ↦ ?_
  let C₁ : ℝ := max C₀ 1
  have hC₁ : 1 ≤ C₁ := le_max_right _ _
  let K : ℝ := (84 * β) ^ β * C_ent * M_init * M_last * C₁ ^ β
  refine ⟨K, 1, fun dims hdims hbal ↦ ?_⟩
  have hbal₁ : ∀ s s', (dims s : ℝ) ≤ C₁ * (dims s' : ℝ) := fun s s' ↦
    (hbal s s').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  let dims' := prefixDims dims
  let n₀ : ℕ := dims ⟨0, Nat.zero_lt_succ (q + 2)⟩
  let n_prev : ℕ := dims ⟨q + 1, Nat.lt_succ_of_lt (Nat.lt_succ_self (q + 1))⟩
  let n_last : ℕ := dims ⟨q + 2, Nat.lt_succ_self (q + 2)⟩
  have hn₀ : 1 ≤ n₀ := hdims ⟨0, Nat.zero_lt_succ (q + 2)⟩
  have hn_prev : 1 ≤ n_prev := hdims ⟨q + 1, Nat.lt_succ_of_lt (Nat.lt_succ_self (q + 1))⟩
  have hn_last : 1 ≤ n_last := hdims ⟨q + 2, Nat.lt_succ_self (q + 2)⟩
  let D : ℝ := ∏ r : Fin (q + 1), (dims ⟨r.1 + 1, by omega⟩ : ℝ)
  have hD_pos : 0 < D := Finset.prod_pos fun r _ ↦ Nat.cast_pos.mpr (hdims _)
  let P' := randomMatrixProd A' dims'
  let B_mat := lastSliceMat A dims
  let Δ : Fin n₀ → Ω → ℝ := fun i ω ↦
    (∑ k : Fin n_last, |(P' ω * B_mat ω) i k|) -
      (n_last : ℝ) * rowCondAbsMean μ n_prev (fun j ↦ A r_last j 0) (P' ω i)
  have hrow := fun i : Fin n₀ ↦ row_product_sub_cond_rpow_le hβ_ge1 hn_prev hn_last
    hindep hiid hmean hmom_last
    (fun i' j' ↦ hC_ent A' dims' (iIndepFun_init_of_succ hindep)
      (fun r a b ↦ hiid ⟨r.1, Nat.lt_succ_of_lt r.2⟩ a b)
      (fun r ↦ hmean ⟨r.1, Nat.lt_succ_of_lt r.2⟩) hmom_init i' j') i
  set s : ℝ := (n_last : ℝ)⁻¹ * D ^ (-(1 / 2 : ℝ))
  have hs_pos : 0 < s := by positivity
  have hne₀ : (Finset.univ : Finset (Fin n₀)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn₀⟩⟩
  have hdom_pw : ∀ ω : Ω,
      |s * ‖randomMatrixProd A dims ω‖ - reducedCondOp μ A dims ω| ^ (2 * β) ≤
        s ^ (2 * β) * ∑ i : Fin n₀, |Δ i ω| ^ (2 * β) := by
    intro ω
    have hnorm_eq : s * ‖randomMatrixProd A dims ω‖ =
        Finset.univ.sup' hne₀ (fun i : Fin n₀ ↦ s * ∑ k : Fin n_last, |(P' ω * B_mat ω) i k|) := by
      rw [randomMatrixProd_succ, linfty_opNorm_eq_sup'_sum_abs hn₀]
      exact mul_sup'_eq_of_nonneg hne₀ hs_pos.le _
    have hn_last_ne : (n_last : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hred_eq : reducedCondOp μ A dims ω = Finset.univ.sup' hne₀ (fun i : Fin n₀ ↦
        s * ((n_last : ℝ) * rowCondAbsMean μ n_prev (fun j ↦ A r_last j 0) (P' ω i))) := by
      rw [reducedCondOp_eq_of_pos μ A hn₀ ω,
        mul_sup'_eq_of_nonneg hne₀ (Real.rpow_nonneg hD_pos.le _)]
      refine Finset.sup'_congr hne₀ rfl fun i _ ↦ ?_
      dsimp only [s]
      calc D ^ (-(1 / 2 : ℝ)) * rowCondAbsMean μ n_prev (fun j ↦ A r_last j 0) (P' ω i)
          = ((n_last : ℝ)⁻¹ * (n_last : ℝ)) * D ^ (-(1 / 2 : ℝ)) *
              rowCondAbsMean μ n_prev (fun j ↦ A r_last j 0) (P' ω i) := by
            rw [inv_mul_cancel₀ hn_last_ne, one_mul]
        _ = (n_last : ℝ)⁻¹ * D ^ (-(1 / 2 : ℝ)) *
              ((n_last : ℝ) * rowCondAbsMean μ n_prev (fun j ↦ A r_last j 0) (P' ω i)) := by ring
    rw [hnorm_eq, hred_eq]
    refine (Real.rpow_le_rpow (abs_nonneg _) (abs_sup'_sub_sup'_le hne₀ _ _) h2β_pos.le).trans ?_
    have hpull : (Finset.univ.sup' hne₀ fun i : Fin n₀ ↦
        |s * ∑ k : Fin n_last, |(P' ω * B_mat ω) i k| -
          s * ((n_last : ℝ) * rowCondAbsMean μ n_prev (fun j ↦ A r_last j 0) (P' ω i))|) =
        s * Finset.univ.sup' hne₀ fun i : Fin n₀ ↦ |Δ i ω| := by
      rw [mul_sup'_eq_of_nonneg hne₀ hs_pos.le]
      exact Finset.sup'_congr hne₀ rfl fun i _ ↦ by rw [← mul_sub, abs_mul, abs_of_pos hs_pos]
    rw [hpull, Real.mul_rpow hs_pos.le
      ((abs_nonneg _).trans
        (Finset.le_sup' (fun i : Fin n₀ ↦ |Δ i ω|) (Finset.mem_univ (⟨0, hn₀⟩ : Fin n₀))))]
    exact mul_le_mul_of_nonneg_left (rpow_sup'_abs_le_sum hne₀ (2 * β) _)
      (Real.rpow_nonneg hs_pos.le _)
  have hU_ae : AEMeasurable (fun ω ↦
      |s * ‖randomMatrixProd A dims ω‖ - reducedCondOp μ A dims ω| ^ (2 * β)) μ := by
    have h1 : AEMeasurable (fun ω ↦ s * ‖randomMatrixProd A dims ω‖) μ := by
      have hnorm : (fun ω ↦ ‖randomMatrixProd A dims ω‖) = fun ω ↦ Finset.univ.sup' hne₀
          (fun i : Fin n₀ ↦ ∑ k : Fin n_last, |randomMatrixProd A dims ω i k|) :=
        funext fun ω ↦ linfty_opNorm_eq_sup'_sum_abs hn₀ _
      rw [show (fun ω ↦ s * ‖randomMatrixProd A dims ω‖) =
        fun ω ↦ s * (fun ω' ↦ ‖randomMatrixProd A dims ω'‖) ω from rfl, hnorm]
      refine aemeasurable_const.mul (aemeasurable_finset_sup' Finset.univ hne₀ fun i _ ↦ ?_)
      exact Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
        continuous_abs.measurable.comp_aemeasurable
          (aemeasurable_randomMatrixProd_apply dims hA_ae i k)
    have hmRow_cont : Continuous (rowCondAbsMean μ n_prev (fun j ↦ A r_last j 0)) :=
      continuous_rowCondAbsMean n_prev fun j ↦
        ((hiid r_last j.1 0).symm.memLp_snd hmom_last).integrable h1le_2β
    have h2 : AEMeasurable (reducedCondOp μ A dims) μ := by
      have heq : reducedCondOp μ A dims = fun ω ↦ D ^ (-(1 / 2 : ℝ)) * Finset.univ.sup' hne₀
          (fun i : Fin n₀ ↦ rowCondAbsMean μ n_prev (fun j ↦ A r_last j 0) (P' ω i)) :=
        funext fun ω ↦ reducedCondOp_eq_of_pos μ A hn₀ ω
      rw [heq]
      refine aemeasurable_const.mul (aemeasurable_finset_sup' Finset.univ hne₀ fun i _ ↦ ?_)
      exact hmRow_cont.measurable.comp_aemeasurable (aemeasurable_pi_iff.mpr fun j ↦
        aemeasurable_randomMatrixProd_apply dims'
          (fun r a b ↦ hA_ae ⟨r.1, Nat.lt_succ_of_lt r.2⟩ a b) i j)
    exact (measurable_abs_rpow (2 * β)).comp_aemeasurable (h1.sub h2)
  have hdom_int : Integrable (fun ω ↦ s ^ (2 * β) * ∑ i : Fin n₀, |Δ i ω| ^ (2 * β)) μ :=
    (integrable_finsetSum Finset.univ fun i _ ↦ (hrow i).1).const_mul _
  have hU_int : Integrable (fun ω ↦
      |s * ‖randomMatrixProd A dims ω‖ - reducedCondOp μ A dims ω| ^ (2 * β)) μ :=
    hdom_int.mono' hU_ae.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hdom_pw ω)
  refine ⟨hU_int, (integral_mono hU_int hdom_int hdom_pw).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ (hrow i).1]
  have hsum_le : ∑ i : Fin n₀, ∫ ω, |Δ i ω| ^ (2 * β) ∂μ ≤
      (n₀ : ℝ) * ((84 * β) ^ β * C_ent * M_init * M_last * (n_last : ℝ) ^ β * D ^ β) :=
    (Finset.sum_le_sum fun i _ ↦ (hrow i).2).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rfl)
  have hn_last_pos : (0 : ℝ) < n_last := Nat.cast_pos.mpr hn_last
  have hn₀_pos : (0 : ℝ) < n₀ := Nat.cast_pos.mpr hn₀
  have hs_pow : s ^ (2 * β) * ((n_last : ℝ) ^ β * D ^ β) = (n_last : ℝ) ^ (-β) := by
    dsimp only [s]
    rw [Real.mul_rpow (inv_nonneg.mpr hn_last_pos.le) (Real.rpow_nonneg hD_pos.le _),
      Real.inv_rpow hn_last_pos.le, ← Real.rpow_neg hn_last_pos.le,
      ← Real.rpow_mul hD_pos.le, show -(1 / 2 : ℝ) * (2 * β) = -β by ring]
    calc (n_last : ℝ) ^ (-(2 * β)) * D ^ (-β) * ((n_last : ℝ) ^ β * D ^ β)
        = ((n_last : ℝ) ^ (-(2 * β)) * (n_last : ℝ) ^ β) * (D ^ (-β) * D ^ β) := by ring
      _ = (n_last : ℝ) ^ (-β) := by
          rw [← Real.rpow_add hn_last_pos, ← Real.rpow_add hD_pos,
            show -(2 * β) + β = -β by ring, show -β + β = 0 by ring, Real.rpow_zero, mul_one]
  have hbal_n : (n_last : ℝ) ^ (-β) ≤ C₁ ^ β * (n₀ : ℝ) ^ (-β) :=
    dim_rpow_neg_le_of_balanced hC₁ hn₀_pos
      (hbal₁ ⟨0, Nat.zero_lt_succ (q + 2)⟩ ⟨q + 2, Nat.lt_succ_self (q + 2)⟩) (by positivity)
  have hMi : 0 ≤ M_init :=
    Finset.prod_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hMl : 0 ≤ M_last := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  calc s ^ (2 * β) * ∑ i : Fin n₀, ∫ ω, |Δ i ω| ^ (2 * β) ∂μ
      ≤ s ^ (2 * β) *
          ((n₀ : ℝ) * ((84 * β) ^ β * C_ent * M_init * M_last * (n_last : ℝ) ^ β * D ^ β)) :=
        mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg hs_pos.le _)
    _ = (84 * β) ^ β * C_ent * M_init * M_last * (n₀ : ℝ) *
          (s ^ (2 * β) * ((n_last : ℝ) ^ β * D ^ β)) := by ring
    _ ≤ (84 * β) ^ β * C_ent * M_init * M_last * (n₀ : ℝ) * (C₁ ^ β * (n₀ : ℝ) ^ (-β)) := by
        rw [hs_pow]; exact mul_le_mul_of_nonneg_left hbal_n (by positivity)
    _ = K * (n₀ : ℝ) ^ (-(β - 1)) := by
        dsimp only [K]
        rw [show (84 * β) ^ β * C_ent * M_init * M_last * (n₀ : ℝ) * (C₁ ^ β * (n₀ : ℝ) ^ (-β)) =
            (84 * β) ^ β * C_ent * M_init * M_last * C₁ ^ β * ((n₀ : ℝ) * (n₀ : ℝ) ^ (-β)) by ring,
          self_mul_rpow hn₀_pos (-β), show (1 : ℝ) + -β = -(β - 1) by ring]

end ConditionalRowConcentration

/-! ### 3. Steps 2, 3, and 4: Normal Approximation and Fluctuation Control on $P'$ -/

section ReducedCondOpLimit

private lemma row_sq_bad_prob_sum_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : ℕ} {β : ℝ} (hβ : 1 ≤ β) (C₁ : ℝ) (hC₁ : 1 ≤ C₁)
    {A' : Fin (q + 1) → ℕ → ℕ → Ω → ℝ}
    (hindep' : iIndepFun (fun u : Fin (q + 1) × ℕ × ℕ ↦ A' u.1 u.2.1 u.2.2) μ)
    (hiid' : ∀ r i j, IdentDistrib (A' r i j) (A' r 0 0) μ μ)
    (hmean' : ∀ r, ∫ ω, A' r 0 0 ω ∂μ = 0)
    (hvar' : ∀ r, ∫ ω, (A' r 0 0 ω) ^ 2 ∂μ = 1)
    (hmom4' : ∀ r, MemLp (A' r 0 0) (ENNReal.ofReal (4 * β)) μ) {η : ℝ} (hη : 0 < η) :
    ∃ K₁ : ℝ, 0 ≤ K₁ ∧
      ∀ dims' : Fin (q + 2) → ℕ,
        (∀ s, 1 ≤ dims' s) →
        (∀ s s', (dims' s : ℝ) ≤ C₁ * (dims' s' : ℝ)) →
        ∑ i : Fin (dims' ⟨0, Nat.zero_lt_succ (q + 1)⟩),
          μ.real {ω | η ≤ |(∑ j : Fin (dims' ⟨q + 1, Nat.lt_succ_self (q + 1)⟩),
            (randomMatrixProd A' dims' ω i j) ^ 2) /
              (∏ r : Fin (q + 1), (dims' ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ)) - 1|} ≤
          K₁ * (dims' ⟨0, Nat.zero_lt_succ (q + 1)⟩ : ℝ) ^ (-(β - 1)) := by
  obtain ⟨C_sq, hCsq0, hC_sq⟩ :=
    exists_const_concentration_row_sq_randomMatrixProd (p := q + 1) (Nat.succ_pos q) hβ
  obtain ⟨_, _, hC_ent⟩ :=
    exists_const_moment_randomMatrixProd_entry (p := q + 1) (Nat.succ_pos q)
      (α := 2 * β) (by linarith)
  have h2β_pos : 0 < 2 * β := by linarith
  have h4β_pos : 0 < 4 * β := by linarith
  have h2le_4β : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (4 * β) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hmom2' : ∀ r, MemLp (A' r 0 0) 2 μ := fun r ↦ (hmom4' r).mono_exponent h2le_4β
  let M4 : ℝ := ∏ r : Fin (q + 1), ∫ ω, |A' r 0 0 ω| ^ (4 * β) ∂μ
  have hM4_nn : 0 ≤ M4 :=
    Finset.prod_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  let K₁ : ℝ := C_sq * M4 * ((q + 1 : ℕ) : ℝ) * C₁ ^ β / η ^ (2 * β)
  refine ⟨K₁, by positivity, fun dims' hdims' hbal' ↦ ?_⟩
  let D : ℝ := ∏ r : Fin (q + 1), (dims' ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ)
  let P' := randomMatrixProd A' dims'
  let n₀ : ℕ := dims' ⟨0, Nat.zero_lt_succ (q + 1)⟩
  let n_prev : ℕ := dims' ⟨q + 1, Nat.lt_succ_self (q + 1)⟩
  let D' : ℝ := ∏ r : Fin q, (dims' ⟨r.1 + 1, by omega⟩ : ℝ)
  have hD_eq : D = D' * (n_prev : ℝ) :=
    Fin.prod_univ_castSucc fun r : Fin (q + 1) ↦ (dims' ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ)
  have hD_pos : 0 < D := Finset.prod_pos fun r _ ↦ Nat.cast_pos.mpr (hdims' _)
  have hn₀_pos : (0 : ℝ) < n₀ := Nat.cast_pos.mpr (hdims' _)
  have hmom_4β : ∀ r, MemLp (A' r 0 0) (ENNReal.ofReal (2 * (2 * β))) μ := fun r ↦ by
    simpa [show 2 * (2 * β) = 4 * β by ring] using hmom4' r
  have hrow_prob : ∀ i : Fin n₀,
      μ.real {ω | η ≤ |(∑ j : Fin n_prev, (P' ω i j) ^ 2) / D - 1|} ≤
        K₁ * (n₀ : ℝ) ^ (-β) := by
    intro i
    have hsq_mean : ∀ j : Fin n_prev, ∫ ω', (P' ω' i j) ^ 2 ∂μ = D' := fun j ↦ by
      rw [integral_sq_randomMatrixProd_entry (Nat.succ_pos q) A' dims' hindep' hiid' hmean'
        hmom2' i j]
      simp_rw [hvar', Finset.prod_const_one, mul_one]
      rfl
    have hdiff_eq : ∀ ω : Ω,
        ∑ j : Fin n_prev, ((P' ω i j) ^ 2 - ∫ ω', (P' ω' i j) ^ 2 ∂μ) =
          (∑ j : Fin n_prev, (P' ω i j) ^ 2) - D := fun ω ↦ by
      simp_rw [hsq_mean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_comm (n_prev : ℝ), ← hD_eq]
    have hP'_sq_Lp : ∀ j : Fin n_prev,
        MemLp (fun ω ↦ (P' ω i j) ^ 2) (ENNReal.ofReal (2 * β)) μ := fun j ↦ by
      have h1 := memLp_rpow_of_memLp_abs two_pos h4β_pos
        ((hC_ent A' dims' hindep' hiid' hmean' hmom_4β i j).1.mono_exponent
          (by rw [show 2 * (2 * β) = 4 * β by ring]))
      rw [show 4 * β / 2 = 2 * β by ring] at h1
      exact h1.ae_eq (ae_of_all _ fun ω ↦ by dsimp only; rw [Real.rpow_two, sq_abs])
    have hint_diff : Integrable
        (fun ω ↦ |(∑ j : Fin n_prev, (P' ω i j) ^ 2) - D| ^ (2 * β)) μ :=
      integrable_abs_rpow_of_memLp h2β_pos
        ((memLp_finsetSum Finset.univ fun j _ ↦ hP'_sq_Lp j).sub (memLp_const D))
    have hconc : ∫ ω, |(∑ j : Fin n_prev, (P' ω i j) ^ 2) - D| ^ (2 * β) ∂μ ≤
        C_sq * D ^ (2 * β) *
          (∑ r : Fin (q + 1), (dims' ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ) ^ (-β)) * M4 := by
      refine (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)).symm.trans_le
        (hC_sq A' dims' hdims' hindep' hiid' hmean' hmom4' i)
      rw [hdiff_eq ω]
    have hsum_rpow : ∑ r : Fin (q + 1), (dims' ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ) ^ (-β) ≤
        ((q + 1 : ℕ) : ℝ) * (C₁ ^ β * (n₀ : ℝ) ^ (-β)) :=
      (Finset.sum_le_sum fun r _ ↦ dim_rpow_neg_le_of_balanced hC₁ hn₀_pos
        (hbal' ⟨0, Nat.zero_lt_succ (q + 1)⟩ ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩)
        (by positivity)).trans_eq (by simp)
    have hset : {ω : Ω | η ≤ |(∑ j : Fin n_prev, (P' ω i j) ^ 2) / D - 1|} =
        {ω : Ω | (η * D) ^ (2 * β) ≤ |(∑ j : Fin n_prev, (P' ω i j) ^ 2) - D| ^ (2 * β)} := by
      ext ω; simp only [Set.mem_ofPred_eq]
      rw [div_sub_one hD_pos.ne', abs_div, abs_of_pos hD_pos, le_div_iff₀ hD_pos,
        Real.rpow_le_rpow_iff (by positivity) (abs_nonneg _) h2β_pos]
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun ω ↦ Real.rpow_nonneg (abs_nonneg _) (2 * β))
      hint_diff ((η * D) ^ (2 * β))
    have hηD_pos : 0 < (η * D) ^ (2 * β) := Real.rpow_pos_of_pos (mul_pos hη hD_pos) _
    rw [hset]
    have hint_bound : ∫ ω, |(∑ j : Fin n_prev, (P' ω i j) ^ 2) - D| ^ (2 * β) ∂μ ≤
        C_sq * D ^ (2 * β) * (((q + 1 : ℕ) : ℝ) * (C₁ ^ β * (n₀ : ℝ) ^ (-β))) * M4 :=
      hconc.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum_rpow (by positivity)) hM4_nn)
    refine ((le_div_iff₀' hηD_pos).mpr (hmarkov.trans hint_bound)).trans_eq ?_
    dsimp only [K₁]
    rw [Real.mul_rpow hη.le hD_pos.le]
    field_simp [(Real.rpow_pos_of_pos hD_pos (2 * β)).ne', (Real.rpow_pos_of_pos hη (2 * β)).ne']
  calc ∑ i : Fin n₀, μ.real {ω | η ≤ |(∑ j : Fin n_prev, (P' ω i j) ^ 2) / D - 1|}
      ≤ ∑ _i : Fin n₀, K₁ * (n₀ : ℝ) ^ (-β) := Finset.sum_le_sum fun i _ ↦ hrow_prob i
    _ = K₁ * ((n₀ : ℝ) * (n₀ : ℝ) ^ (-β)) := by simp [mul_assoc, mul_comm]
    _ = K₁ * (n₀ : ℝ) ^ (-(β - 1)) := by
        rw [self_mul_rpow hn₀_pos (-β), show (1 : ℝ) + -β = -(β - 1) by ring]

private lemma row_rpow_bad_prob_sum_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : ℕ} {β : ℝ} (hβ₁ : 1 < β) (C₁ : ℝ)
    {A' : Fin (q + 1) → ℕ → ℕ → Ω → ℝ}
    (hindep' : iIndepFun (fun u : Fin (q + 1) × ℕ × ℕ ↦ A' u.1 u.2.1 u.2.2) μ)
    (hiid' : ∀ r i j, IdentDistrib (A' r i j) (A' r 0 0) μ μ)
    (hmean' : ∀ r, ∫ ω, A' r 0 0 ω ∂μ = 0)
    (hmom4' : ∀ r, MemLp (A' r 0 0) (ENNReal.ofReal (4 * β)) μ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ (K₂ : ℝ) (N₀ : ℕ), 0 ≤ K₂ ∧
      ∀ dims' : Fin (q + 2) → ℕ,
        (∀ s, N₀ ≤ dims' s) →
        (∀ s, 1 ≤ dims' s) →
        (∀ s s', (dims' s : ℝ) ≤ C₁ * (dims' s' : ℝ)) →
        ∑ i : Fin (dims' ⟨0, Nat.zero_lt_succ (q + 1)⟩),
          μ.real {ω | θ * (dims' ⟨0, Nat.zero_lt_succ (q + 1)⟩ : ℝ) ^ (((q + 1 : ℕ) : ℝ) * β) ≤
            ∑ j : Fin (dims' ⟨q + 1, Nat.lt_succ_self (q + 1)⟩),
              |randomMatrixProd A' dims' ω i j| ^ (2 * β)} ≤
          K₂ * (dims' ⟨0, Nat.zero_lt_succ (q + 1)⟩ : ℝ) ^ (-(2 * (β - 1))) := by
  have hβ : 1 ≤ β := hβ₁.le
  have h4β_pos : 0 < 4 * β := by linarith
  have h2β_pos : 0 < 2 * β := by linarith
  obtain ⟨C_fl, hCfl0, hC_fl⟩ :=
    exists_const_posPart_sq_row_rpow_randomMatrixProd (p := q + 1) (Nat.succ_pos q) hβ C₁
  obtain ⟨_, _, hC_ent⟩ :=
    exists_const_moment_randomMatrixProd_entry (p := q + 1) (Nat.succ_pos q)
      (α := 2 * β) (by linarith)
  let M2 : ℝ := ∏ r : Fin (q + 1), ∫ ω', |A' r 0 0 ω'| ^ (2 * β) ∂μ
  let M4 : ℝ := ∏ r : Fin (q + 1), ∫ ω, |A' r 0 0 ω| ^ (4 * β) ∂μ
  have hM2_nn : 0 ≤ M2 :=
    Finset.prod_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hM4_nn : 0 ≤ M4 :=
    Finset.prod_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have htend_shift : Filter.Tendsto
      (fun m : ℕ ↦ C₁ * C_fl * M2 * (m : ℝ) ^ (-(β - 1))) Filter.atTop (nhds 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hβ₁)).comp tendsto_natCast_atTop_atTop).const_mul
        (C₁ * C_fl * M2)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp htend_shift).2 (θ / 2) (half_pos hθ))
  let K₂ : ℝ := 4 * C_fl * M4 / θ ^ 2
  refine ⟨K₂, N₀, by positivity, fun dims' hN₀_dims hdims' hbal' ↦ ?_⟩
  let m₀ : ℕ := dims' ⟨0, Nat.zero_lt_succ (q + 1)⟩
  let n₀ : ℝ := (m₀ : ℝ)
  let n_prev : ℕ := dims' ⟨q + 1, Nat.lt_succ_self (q + 1)⟩
  let P' := randomMatrixProd A' dims'
  have hn₀_pos : 0 < n₀ := Nat.cast_pos.mpr (hdims' _)
  have hshift_lt : C₁ * C_fl * M2 * n₀ ^ (-(β - 1)) < θ / 2 := hN₀ m₀ (hN₀_dims _)
  have hshift_le : (n_prev : ℝ) * (C_fl * n₀ ^ ((q : ℝ) * β) * M2) ≤
      (θ / 2) * n₀ ^ (((q + 1 : ℕ) : ℝ) * β) := by
    have hbal_prev : (n_prev : ℝ) ≤ C₁ * n₀ :=
      hbal' ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ ⟨0, Nat.zero_lt_succ (q + 1)⟩
    have hexp : n₀ * n₀ ^ ((q : ℝ) * β) =
        n₀ ^ (-(β - 1)) * n₀ ^ (((q + 1 : ℕ) : ℝ) * β) := by
      rw [self_mul_rpow hn₀_pos, ← Real.rpow_add hn₀_pos]
      congr 1; push_cast; ring
    calc (n_prev : ℝ) * (C_fl * n₀ ^ ((q : ℝ) * β) * M2)
        ≤ (C₁ * n₀) * (C_fl * n₀ ^ ((q : ℝ) * β) * M2) :=
          mul_le_mul_of_nonneg_right hbal_prev (by positivity)
      _ = (C₁ * C_fl * M2 * n₀ ^ (-(β - 1))) * n₀ ^ (((q + 1 : ℕ) : ℝ) * β) := by
          calc (C₁ * n₀) * (C_fl * n₀ ^ ((q : ℝ) * β) * M2)
              = (C₁ * C_fl * M2) * (n₀ * n₀ ^ ((q : ℝ) * β)) := by ring
            _ = (C₁ * C_fl * M2 * n₀ ^ (-(β - 1))) * n₀ ^ (((q + 1 : ℕ) : ℝ) * β) := by
                rw [hexp]; ring
      _ ≤ (θ / 2) * n₀ ^ (((q + 1 : ℕ) : ℝ) * β) :=
          mul_le_mul_of_nonneg_right hshift_lt.le (Real.rpow_nonneg hn₀_pos.le _)
  have hmom_4β : ∀ r, MemLp (A' r 0 0) (ENNReal.ofReal (2 * (2 * β))) μ := fun r ↦ by
    simpa [show 2 * (2 * β) = 4 * β by ring] using hmom4' r
  have hrow_prob : ∀ i : Fin m₀,
      μ.real {ω | θ * n₀ ^ (((q + 1 : ℕ) : ℝ) * β) ≤
        ∑ j : Fin n_prev, |P' ω i j| ^ (2 * β)} ≤ K₂ * n₀ ^ (1 - 2 * β) := by
    intro i
    let c₀ : ℝ := C_fl * n₀ ^ ((q : ℝ) * β) * M2
    let Z : Ω → ℝ := fun ω ↦ ∑ j : Fin n_prev, (|P' ω i j| ^ (2 * β) - c₀)
    have hZ_L2 : MemLp Z 2 μ := by
      refine memLp_finsetSum Finset.univ fun j _ ↦ ?_
      have h1 := memLp_rpow_of_memLp_abs h2β_pos h4β_pos
        ((hC_ent A' dims' hindep' hiid' hmean' hmom_4β i j).1.mono_exponent
          (by rw [show 2 * (2 * β) = 4 * β by ring]))
      rw [show (4 * β) / (2 * β) = (2 : ℝ) by field_simp [h2β_pos.ne']; ring,
        show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] at h1
      exact h1.sub (memLp_const c₀)
    have hpos_int : Integrable (fun ω ↦ (max (Z ω) 0) ^ 2) μ :=
      hZ_L2.integrable_sq.mono'
        (((hZ_L2.aemeasurable.sup aemeasurable_const).pow_const 2).aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact (pow_le_pow_left₀ (le_max_right _ _)
            (max_le (le_abs_self _) (abs_nonneg _)) 2).trans_eq (sq_abs _))
    let t : ℝ := ((θ / 2) * n₀ ^ (((q + 1 : ℕ) : ℝ) * β)) ^ 2
    have ht_pos : 0 < t := pow_pos (mul_pos (half_pos hθ) (Real.rpow_pos_of_pos hn₀_pos _)) 2
    have hsub_event :
        {ω : Ω | θ * n₀ ^ (((q + 1 : ℕ) : ℝ) * β) ≤ ∑ j : Fin n_prev, |P' ω i j| ^ (2 * β)} ⊆
        {ω : Ω | t ≤ (max (Z ω) 0) ^ 2} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hZ_eq : Z ω = (∑ j : Fin n_prev, |P' ω i j| ^ (2 * β)) - (n_prev : ℝ) * c₀ := by
        dsimp only [Z]; simp [Finset.sum_sub_distrib]
      exact pow_le_pow_left₀ (by positivity)
        ((by rw [hZ_eq]; dsimp only [c₀]; linarith :
          (θ / 2) * n₀ ^ (((q + 1 : ℕ) : ℝ) * β) ≤ Z ω).trans (le_max_left _ _)) 2
    have hfl := hC_fl A' dims' hdims' hbal' hindep' hiid' hmean' hmom4' i
    simp only [Nat.add_sub_cancel] at hfl
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun ω ↦ sq_nonneg (max (Z ω) 0)) hpos_int t
    calc μ.real {ω | θ * n₀ ^ (((q + 1 : ℕ) : ℝ) * β) ≤ ∑ j : Fin n_prev, |P' ω i j| ^ (2 * β)}
        ≤ (∫ ω, (max (Z ω) 0) ^ 2 ∂μ) / t :=
          (measureReal_mono hsub_event).trans ((le_div_iff₀' ht_pos).mpr hmarkov)
      _ ≤ (C_fl * n₀ ^ (2 * β * (q : ℝ) + 1) * M4) / t :=
          div_le_div_of_nonneg_right hfl ht_pos.le
      _ = K₂ * n₀ ^ (1 - 2 * β) := by
          dsimp only [K₂, t]
          rw [mul_pow, ← Real.rpow_natCast (n₀ ^ _), ← Real.rpow_mul hn₀_pos.le]
          have hpow_div : n₀ ^ (2 * β * (q : ℝ) + 1) /
              n₀ ^ ((((q + 1 : ℕ) : ℝ) * β) * (2 : ℕ)) = n₀ ^ (1 - 2 * β) := by
            rw [← Real.rpow_sub hn₀_pos]; congr 1; push_cast; ring
          rw [show (C_fl * n₀ ^ (2 * β * (q : ℝ) + 1) * M4) /
                ((θ / 2) ^ 2 * n₀ ^ ((((q + 1 : ℕ) : ℝ) * β) * (2 : ℕ))) =
              (C_fl * M4 / (θ / 2) ^ 2) * (n₀ ^ (2 * β * (q : ℝ) + 1) /
                n₀ ^ ((((q + 1 : ℕ) : ℝ) * β) * (2 : ℕ))) by ring, hpow_div]
          congr 1; field_simp [hθ.ne']; ring
  calc ∑ i : Fin m₀, μ.real {ω | θ * n₀ ^ (((q + 1 : ℕ) : ℝ) * β) ≤
        ∑ j : Fin n_prev, |P' ω i j| ^ (2 * β)}
      ≤ ∑ _i : Fin m₀, K₂ * n₀ ^ (1 - 2 * β) := Finset.sum_le_sum fun i _ ↦ hrow_prob i
    _ = K₂ * (n₀ * n₀ ^ (1 - 2 * β)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [n₀]
        ring
    _ = K₂ * n₀ ^ (-(2 * (β - 1))) := by
        rw [self_mul_rpow hn₀_pos (1 - 2 * β), show 1 + (1 - 2 * β) = -(2 * (β - 1)) by ring]

private lemma reducedCondOp_row_good_lt
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} {β : ℝ} (hβ : 1 ≤ β) (hβ₂ : β ≤ 3 / 2)
    {B₀ : ℕ → Ω → ℝ}
    (hindep_col : iIndepFun (fun j : Fin m ↦ B₀ j.1) μ)
    (hiid_col : ∀ j : Fin m, IdentDistrib (B₀ j.1) (B₀ 0) μ μ)
    (hmean0 : ∫ ω, B₀ 0 ω ∂μ = 0) (hvar0 : ∫ ω, (B₀ 0 ω) ^ 2 ∂μ = 1)
    (hmom0 : MemLp (B₀ 0) (ENNReal.ofReal (2 * β)) μ)
    {D n₀ C₁ k_exp ε : ℝ} (hD_pos : 0 < D) (hn₀_pos : 0 < n₀) (hC₁ : 1 ≤ C₁)
    (hε : 0 < ε)
    (hD_bal : D ^ (-β) ≤ C₁ ^ (k_exp * β) * n₀ ^ (-(k_exp * β)))
    (v : Fin m → ℝ)
    (h_sq : |(∑ j : Fin m, (v j) ^ 2) / D - 1| <
      min (1 / 2) (ε / (2 * (Real.sqrt (2 / Real.pi) + 1))))
    (h_rpow : ∑ j : Fin m, |v j| ^ (2 * β) <
      (ε / (2 * (4 * (2 : ℝ) ^ (β - 1 / 2) * (∫ ω, |B₀ 0 ω| ^ (2 * β) ∂μ + 1) *
        C₁ ^ (k_exp * β)))) * n₀ ^ (k_exp * β)) :
    |D ^ (-(1 / 2 : ℝ)) * rowCondAbsMean μ m B₀ v - Real.sqrt (2 / Real.pi)| < ε := by
  let L₀ : ℝ := Real.sqrt (2 / Real.pi)
  let M_last : ℝ := ∫ ω, |B₀ 0 ω| ^ (2 * β) ∂μ
  have hM_last_nn : 0 ≤ M_last := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  let η : ℝ := min (1 / 2) (ε / (2 * (L₀ + 1)))
  let K_stein : ℝ := 4 * (2 : ℝ) ^ (β - 1 / 2) * (M_last + 1) * C₁ ^ (k_exp * β)
  have hK_stein_pos : 0 < K_stein := by positivity
  let θ : ℝ := ε / (2 * K_stein)
  set S₂ : ℝ := ∑ j : Fin m, (v j) ^ 2
  set S₂β : ℝ := ∑ j : Fin m, |v j| ^ (2 * β)
  have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  have hS₂_half : D / 2 < S₂ := by
    have hdiv : 1 / 2 < S₂ / D := (by linarith : (1 / 2 : ℝ) ≤ 1 - η).trans_lt
      (by linarith [(abs_lt.mp h_sq).1])
    have hmul := (lt_div_iff₀ hD_pos).mp hdiv
    linarith
  have hS₂_pos : 0 < S₂ := (half_pos hD_pos).trans hS₂_half
  have hterm1 : |D ^ (-(1 / 2 : ℝ)) * (L₀ * Real.sqrt S₂) - L₀| < ε / 2 := by
    have hsqrt_div : D ^ (-(1 / 2 : ℝ)) * Real.sqrt S₂ = Real.sqrt (S₂ / D) := by
      rw [Real.sqrt_div hS₂_nn, Real.sqrt_eq_rpow D, Real.rpow_neg hD_pos.le, inv_mul_eq_div]
    have heq : D ^ (-(1 / 2 : ℝ)) * (L₀ * Real.sqrt S₂) - L₀ = L₀ * (Real.sqrt (S₂ / D) - 1) := by
      calc D ^ (-(1 / 2 : ℝ)) * (L₀ * Real.sqrt S₂) - L₀
          = L₀ * (D ^ (-(1 / 2 : ℝ)) * Real.sqrt S₂) - L₀ := by ring
        _ = L₀ * (Real.sqrt (S₂ / D) - 1) := by rw [hsqrt_div]; ring
    rw [heq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : L₀ * |Real.sqrt (S₂ / D) - 1| ≤ (L₀ + 1) * |S₂ / D - 1| :=
      (mul_le_mul_of_nonneg_left (abs_sqrt_sub_one_le (div_nonneg hS₂_nn hD_pos.le))
        (Real.sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
    have hη_eps : (L₀ + 1) * η ≤ ε / 2 := by
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq ?_
      field_simp [(by positivity : L₀ + 1 ≠ 0)]
    exact (h1.trans_lt (mul_lt_mul_of_pos_left h_sq (by positivity))).trans_le hη_eps
  have hstein := abs_integral_abs_weighted_sum_sub_sqrt_two_div_pi_le
    (B := fun j : Fin m ↦ B₀ j.1) (a := v) hβ hβ₂ hindep_col
    (fun j ↦ (hiid_col j).integral_eq.trans hmean0)
    (fun j ↦ (hiid_col j).sq.integral_eq.trans hvar0)
    (fun j ↦ (hiid_col j).symm.memLp_snd hmom0) hS₂_pos
  have hstein' : |rowCondAbsMean μ m B₀ v - L₀ * Real.sqrt S₂| ≤
      4 * S₂ ^ ((1 : ℝ) / 2 - β) * S₂β * M_last := by
    refine hstein.trans_eq ?_
    have hmom_eq : ∀ j : Fin m, ∫ ω', |B₀ j.1 ω'| ^ (2 * β) ∂μ = M_last :=
      fun j ↦ identDistrib_integral_abs_rpow (hiid_col j) (2 * β)
    simp_rw [hmom_eq, ← Finset.sum_mul, mul_assoc]
    rfl
  have hS₂_rpow : S₂ ^ ((1 : ℝ) / 2 - β) ≤ (2 : ℝ) ^ (β - 1 / 2) * D ^ ((1 : ℝ) / 2 - β) := by
    calc S₂ ^ ((1 : ℝ) / 2 - β)
        ≤ (D * 2⁻¹) ^ ((1 : ℝ) / 2 - β) := by
          rw [← div_eq_mul_inv]
          exact Real.rpow_le_rpow_of_nonpos (half_pos hD_pos) hS₂_half.le (by linarith)
      _ = (2 : ℝ) ^ (β - 1 / 2) * D ^ ((1 : ℝ) / 2 - β) := by
          rw [Real.mul_rpow hD_pos.le (by norm_num), Real.inv_rpow zero_le_two,
            ← Real.rpow_neg zero_le_two, show -((1 : ℝ) / 2 - β) = β - 1 / 2 by ring, mul_comm]
  have hS₂β_nn : 0 ≤ S₂β := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hterm2 : D ^ (-(1 / 2 : ℝ)) * |rowCondAbsMean μ m B₀ v - L₀ * Real.sqrt S₂| < ε / 2 := by
    have hD_comb : D ^ (-(1 / 2 : ℝ)) * D ^ ((1 : ℝ) / 2 - β) = D ^ (-β) := by
      rw [← Real.rpow_add hD_pos]; congr 1; ring
    have hn₀_cancel : n₀ ^ (-(k_exp * β)) * n₀ ^ (k_exp * β) = 1 := by
      rw [← Real.rpow_add hn₀_pos, neg_add_cancel, Real.rpow_zero]
    calc D ^ (-(1 / 2 : ℝ)) * |rowCondAbsMean μ m B₀ v - L₀ * Real.sqrt S₂|
        ≤ D ^ (-(1 / 2 : ℝ)) *
            (4 * ((2 : ℝ) ^ (β - 1 / 2) * D ^ ((1 : ℝ) / 2 - β)) * S₂β * (M_last + 1)) := by
          refine mul_le_mul_of_nonneg_left (hstein'.trans ?_) (Real.rpow_nonneg hD_pos.le _)
          exact mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hS₂_rpow (by norm_num)) hS₂β_nn)
            (by linarith) hM_last_nn (by positivity)
      _ = 4 * (2 : ℝ) ^ (β - 1 / 2) * (M_last + 1) * D ^ (-β) * S₂β := by
          rw [show D ^ (-(1 / 2 : ℝ)) *
              (4 * ((2 : ℝ) ^ (β - 1 / 2) * D ^ ((1 : ℝ) / 2 - β)) * S₂β * (M_last + 1)) =
            4 * (2 : ℝ) ^ (β - 1 / 2) * (M_last + 1) *
              (D ^ (-(1 / 2 : ℝ)) * D ^ ((1 : ℝ) / 2 - β)) * S₂β by ring, hD_comb]
      _ ≤ K_stein * n₀ ^ (-(k_exp * β)) * S₂β := by
          refine (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hD_bal (by positivity)) hS₂β_nn).trans_eq ?_
          dsimp only [K_stein]; ring
      _ < K_stein * n₀ ^ (-(k_exp * β)) * (θ * n₀ ^ (k_exp * β)) :=
          mul_lt_mul_of_pos_left h_rpow (by positivity)
      _ = ε / 2 := by
          rw [show K_stein * n₀ ^ (-(k_exp * β)) * (θ * n₀ ^ (k_exp * β)) =
            K_stein * θ * (n₀ ^ (-(k_exp * β)) * n₀ ^ (k_exp * β)) by ring, hn₀_cancel, mul_one]
          dsimp only [θ]; field_simp [hK_stein_pos.ne']
  have htri : |D ^ (-(1 / 2 : ℝ)) * rowCondAbsMean μ m B₀ v - L₀| ≤
      D ^ (-(1 / 2 : ℝ)) * |rowCondAbsMean μ m B₀ v - L₀ * Real.sqrt S₂| +
        |D ^ (-(1 / 2 : ℝ)) * (L₀ * Real.sqrt S₂) - L₀| := by
    rw [show D ^ (-(1 / 2 : ℝ)) * rowCondAbsMean μ m B₀ v - L₀ =
        D ^ (-(1 / 2 : ℝ)) * (rowCondAbsMean μ m B₀ v - L₀ * Real.sqrt S₂) +
          (D ^ (-(1 / 2 : ℝ)) * (L₀ * Real.sqrt S₂) - L₀) by ring]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hD_pos _)]
  linarith

private lemma tendstoInProbBalanced_reducedCondOp
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : ℕ} {β : ℝ} (hβ₁ : 1 < β) (hβ₂ : β ≤ 3 / 2)
    {A : Fin (q + 2) → ℕ → ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun u : Fin (q + 2) × ℕ × ℕ ↦ A u.1 u.2.1 u.2.2) μ)
    (hiid : ∀ r i j, IdentDistrib (A r i j) (A r 0 0) μ μ)
    (hmean : ∀ r, ∫ ω, A r 0 0 ω ∂μ = 0)
    (hvar : ∀ r, ∫ ω, (A r 0 0 ω) ^ 2 ∂μ = 1)
    (hmom_init : ∀ r : Fin (q + 1),
      MemLp (prefixArray A r 0 0) (ENNReal.ofReal (4 * β)) μ)
    (hmom_last : MemLp (A ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ 0 0) (ENNReal.ofReal (2 * β)) μ) :
    TendstoInProbBalanced μ (reducedCondOp μ A) (fun _ ↦ Real.sqrt (2 / Real.pi)) := by
  rw [tendstoInProbBalanced_iff]
  intro C₀ ε hε δ hδ
  have hβ : 1 ≤ β := hβ₁.le
  let C₁ : ℝ := max C₀ 1
  have hC₁ : 1 ≤ C₁ := le_max_right _ _
  let r_last : Fin (q + 2) := ⟨q + 1, Nat.lt_succ_self (q + 1)⟩
  let A' := prefixArray A
  let M_last : ℝ := ∫ ω, |A r_last 0 0 ω| ^ (2 * β) ∂μ
  have hM_last_nn : 0 ≤ M_last := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  let L₀ : ℝ := Real.sqrt (2 / Real.pi)
  let η : ℝ := min (1 / 2) (ε / (2 * (L₀ + 1)))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  let K_stein : ℝ := 4 * (2 : ℝ) ^ (β - 1 / 2) * (M_last + 1) * C₁ ^ (((q + 1 : ℕ) : ℝ) * β)
  have hK_stein_pos : 0 < K_stein := by positivity
  let θ : ℝ := ε / (2 * K_stein)
  have hθ_pos : 0 < θ := by positivity
  obtain ⟨K₁, _, hK₁⟩ := row_sq_bad_prob_sum_le hβ C₁ hC₁ (iIndepFun_init_of_succ hindep)
    (fun r i j ↦ hiid ⟨r.1, Nat.lt_succ_of_lt r.2⟩ i j)
    (fun r ↦ hmean ⟨r.1, Nat.lt_succ_of_lt r.2⟩)
    (fun r ↦ hvar ⟨r.1, Nat.lt_succ_of_lt r.2⟩) hmom_init hη_pos
  obtain ⟨K₂, N₀, _, hK₂⟩ := row_rpow_bad_prob_sum_le hβ₁ C₁ (iIndepFun_init_of_succ hindep)
    (fun r i j ↦ hiid ⟨r.1, Nat.lt_succ_of_lt r.2⟩ i j)
    (fun r ↦ hmean ⟨r.1, Nat.lt_succ_of_lt r.2⟩) hmom_init hθ_pos
  have htend₁ : Filter.Tendsto (fun m : ℕ ↦ K₁ * (m : ℝ) ^ (-(β - 1)))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hβ₁)).comp tendsto_natCast_atTop_atTop).const_mul K₁
  have htend₂ : Filter.Tendsto (fun m : ℕ ↦ K₂ * (m : ℝ) ^ (-(2 * (β - 1))))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by linarith : 0 < 2 * (β - 1))).comp
        tendsto_natCast_atTop_atTop).const_mul K₂
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp htend₁).2 (δ / 2) (half_pos hδ))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp htend₂).2 (δ / 2) (half_pos hδ))
  refine ⟨max (max N₀ 1) (max N₁ N₂), fun dims hdims hbal ↦ ?_⟩
  have hdims₁ : ∀ s, 1 ≤ dims s := fun s ↦
    ((le_max_right N₀ 1).trans (le_max_left _ _)).trans (hdims s)
  have hdims_N₀ : ∀ s, N₀ ≤ dims s := fun s ↦
    ((le_max_left N₀ 1).trans (le_max_left _ _)).trans (hdims s)
  have hbal₁ : ∀ s s', (dims s : ℝ) ≤ C₁ * (dims s' : ℝ) := fun s s' ↦
    (hbal s s').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  let dims' := prefixDims dims
  let n₀ : ℕ := dims ⟨0, Nat.zero_lt_succ (q + 2)⟩
  let n_prev : ℕ := dims ⟨q + 1, Nat.lt_succ_of_lt (Nat.lt_succ_self (q + 1))⟩
  have hn₀ : 1 ≤ n₀ := hdims₁ ⟨0, Nat.zero_lt_succ (q + 2)⟩
  let D : ℝ := ∏ r : Fin (q + 1), (dims ⟨r.1 + 1, by omega⟩ : ℝ)
  have hD_pos : 0 < D := Finset.prod_pos fun r _ ↦ Nat.cast_pos.mpr (hdims₁ _)
  let P' := randomMatrixProd A' dims'
  let E₁ : Fin n₀ → Set Ω := fun i ↦ {ω | η ≤ |(∑ j : Fin n_prev, (P' ω i j) ^ 2) / D - 1|}
  let E₂ : Fin n₀ → Set Ω := fun i ↦
    {ω | θ * (n₀ : ℝ) ^ (((q + 1 : ℕ) : ℝ) * β) ≤ ∑ j : Fin n_prev, |P' ω i j| ^ (2 * β)}
  have hsub : {ω : Ω | ε ≤ |reducedCondOp μ A dims ω - L₀|} ⊆
      (⋃ i : Fin n₀, E₁ i) ∪ (⋃ i : Fin n₀, E₂ i) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion] at hω ⊢
    have hne₀ : (Finset.univ : Finset (Fin n₀)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn₀⟩⟩
    have hred : reducedCondOp μ A dims ω = Finset.univ.sup' hne₀ (fun i : Fin n₀ ↦
        D ^ (-(1 / 2 : ℝ)) * rowCondAbsMean μ n_prev (fun j ↦ A r_last j 0) (P' ω i)) := by
      rw [reducedCondOp_eq_of_pos μ A hn₀ ω]
      exact mul_sup'_eq_of_nonneg hne₀ (Real.rpow_nonneg hD_pos.le _) _
    rw [hred] at hω
    obtain ⟨i, _, hi⟩ := exists_le_abs_sub_of_le_abs_sup'_sub hne₀ _ hω
    by_contra! hnot
    have hlt := reducedCondOp_row_good_lt (m := n_prev) (B₀ := fun j ↦ A r_last j 0)
      hβ hβ₂ (iIndepFun_slice_col hindep r_last 0)
      (fun j ↦ hiid r_last j.1 0) (hmean r_last) (hvar r_last) hmom_last hD_pos
      (Nat.cast_pos.mpr hn₀) hC₁ hε
      (prod_dim_rpow_neg_le_of_balanced (k := q + 1) (dims := dims) hC₁ hdims₁ hbal₁
        (by positivity))
      (P' ω i) (lt_of_not_ge (hnot.1 i)) (lt_of_not_ge (hnot.2 i))
    linarith
  have hprob₁ : μ.real (⋃ i : Fin n₀, E₁ i) ≤ δ / 2 :=
    (measureReal_iUnion_fintype_le' E₁).trans
      ((hK₁ dims' (fun s ↦ hdims₁ ⟨s.1, Nat.lt_succ_of_lt s.2⟩)
        (fun s s' ↦ hbal₁ ⟨s.1, Nat.lt_succ_of_lt s.2⟩ ⟨s'.1, Nat.lt_succ_of_lt s'.2⟩)).trans
        (hN₁ n₀ (((le_max_left N₁ N₂).trans (le_max_right _ _)).trans (hdims _))).le)
  have hprob₂ : μ.real (⋃ i : Fin n₀, E₂ i) ≤ δ / 2 :=
    (measureReal_iUnion_fintype_le' E₂).trans
      ((hK₂ dims' (fun s ↦ hdims_N₀ ⟨s.1, Nat.lt_succ_of_lt s.2⟩)
        (fun s ↦ hdims₁ ⟨s.1, Nat.lt_succ_of_lt s.2⟩)
        (fun s s' ↦ hbal₁ ⟨s.1, Nat.lt_succ_of_lt s.2⟩ ⟨s'.1, Nat.lt_succ_of_lt s'.2⟩)).trans
        (hN₂ n₀ (((le_max_right N₁ N₂).trans (le_max_right _ _)).trans (hdims _))).le)
  calc μ.real {ω | ε ≤ |reducedCondOp μ A dims ω - L₀|}
      ≤ μ.real ((⋃ i : Fin n₀, E₁ i) ∪ (⋃ i : Fin n₀, E₂ i)) := measureReal_mono hsub
    _ ≤ μ.real (⋃ i : Fin n₀, E₁ i) + μ.real (⋃ i : Fin n₀, E₂ i) := measureReal_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hprob₁ hprob₂
    _ = δ := add_halves δ

end ReducedCondOpLimit

/-! ### 4. Main Law of Large Numbers for Centered Random Matrix Products -/

section MainTheorem

/-- Balanced multi-index law of large numbers in probability for the
$\ell^\infty \to \ell^\infty$ operator norm of a product $A^{(0)} \cdots A^{(p-1)}$ of $p \ge 2$
independent random matrices with i.i.d. centered unit-variance entries, assuming finite moments of
order $4\alpha$ on the first $p - 1$ factors and finite moment of order $2\alpha$ on the last factor
($\alpha > 1$):
$$n_p^{-1} (n_1 \cdots n_{p-1})^{-1 / 2} \|A^{(0)} \cdots A^{(p-1)}\|_{\ell^\infty \to \ell^\infty}
  \xrightarrow[n_0 \asymp \cdots \asymp n_p \to \infty]{\mathrm{(prob.)}} \sqrt{\frac{2}{\pi}}.$$ -/
theorem tendstoInProbBalanced_centered_randomMatrixProd_opNorm
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℕ} (hp : 2 ≤ p) {α : ℝ} (hα : 1 < α)
    {A : Fin p → ℕ → ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun q : Fin p × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2) μ)
    (hiid : ∀ r i j, IdentDistrib (A r i j) (A r 0 0) μ μ)
    (hmean : ∀ r, ∫ ω, A r 0 0 ω ∂μ = 0)
    (hvar : ∀ r, ∫ ω, (A r 0 0 ω) ^ 2 ∂μ = 1)
    (hmom_init : ∀ r : Fin p, r.1 < p - 1 → MemLp (A r 0 0) (ENNReal.ofReal (4 * α)) μ)
    (hmom_last : MemLp (A ⟨p - 1, by omega⟩ 0 0) (ENNReal.ofReal (2 * α)) μ) :
    TendstoInProbBalanced μ
      (fun (dims : Fin (p + 1) → ℕ) ω ↦
        (dims ⟨p, Nat.lt_succ_self p⟩ : ℝ)⁻¹ *
          (∏ r : Fin (p - 1), (dims ⟨r.1 + 1, by omega⟩ : ℝ)) ^ (-(1 / 2 : ℝ)) *
          ‖randomMatrixProd A dims ω‖)
      (fun _ ↦ Real.sqrt (2 / Real.pi)) := by
  rcases p with _ | _ | q
  · omega
  · omega
  · let β : ℝ := min α (3 / 2)
    have hβ₁ : 1 < β := lt_min hα (by norm_num)
    have hβ₂ : β ≤ 3 / 2 := min_le_right _ _
    have hβ_le_α : β ≤ α := min_le_left _ _
    have hmom_init_4β : ∀ r : Fin (q + 1),
        MemLp (prefixArray A r 0 0) (ENNReal.ofReal (4 * β)) μ := fun r ↦
      (hmom_init ⟨r.1, Nat.lt_succ_of_lt r.2⟩ r.2).mono_exponent
        (ENNReal.ofReal_le_ofReal (by linarith))
    have hmom_init_2β : ∀ r : Fin (q + 1),
        MemLp (prefixArray A r 0 0) (ENNReal.ofReal (2 * β)) μ := fun r ↦
      (hmom_init_4β r).mono_exponent (ENNReal.ofReal_le_ofReal (by linarith))
    have hmom_last_2β : MemLp (A ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ 0 0)
        (ENNReal.ofReal (2 * β)) μ :=
      hmom_last.mono_exponent (ENNReal.ofReal_le_ofReal (by linarith))
    exact TendstoInProbBalanced.of_sub_zero
      (tendstoInProbBalanced_opNorm_sub_reducedCondOp hβ₁ hindep hiid hmean
        hmom_init_2β hmom_last_2β)
      (tendstoInProbBalanced_reducedCondOp hβ₁ hβ₂ hindep hiid hmean hvar
        hmom_init_4β hmom_last_2β)

/-- Specialization of `tendstoInProbBalanced_centered_randomMatrixProd_opNorm` when all $p \ge 2$
random matrix factors have entries with finite absolute moment of order $4\alpha$ ($\alpha > 1$). -/
theorem tendstoInProbBalanced_centered_randomMatrixProd_opNorm_of_forall_memLp_four_mul
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℕ} (hp : 2 ≤ p) {α : ℝ} (hα : 1 < α)
    {A : Fin p → ℕ → ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun q : Fin p × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2) μ)
    (hiid : ∀ r i j, IdentDistrib (A r i j) (A r 0 0) μ μ)
    (hmean : ∀ r, ∫ ω, A r 0 0 ω ∂μ = 0)
    (hvar : ∀ r, ∫ ω, (A r 0 0 ω) ^ 2 ∂μ = 1)
    (hmom : ∀ r, MemLp (A r 0 0) (ENNReal.ofReal (4 * α)) μ) :
    TendstoInProbBalanced μ
      (fun (dims : Fin (p + 1) → ℕ) ω ↦
        (dims ⟨p, Nat.lt_succ_self p⟩ : ℝ)⁻¹ *
          (∏ r : Fin (p - 1), (dims ⟨r.1 + 1, by omega⟩ : ℝ)) ^ (-(1 / 2 : ℝ)) *
          ‖randomMatrixProd A dims ω‖)
      (fun _ ↦ Real.sqrt (2 / Real.pi)) :=
  tendstoInProbBalanced_centered_randomMatrixProd_opNorm hp hα hindep hiid hmean hvar
    (fun r _ ↦ hmom r)
    ((hmom ⟨p - 1, by omega⟩).mono_exponent (ENNReal.ofReal_le_ofReal (by linarith)))

end MainTheorem

/-! ### 5. Intended-Domain Standard Gaussian Witness -/

section GaussianWitness

/-- Intended-domain joint non-vacuity witness for
`tendstoInProbBalanced_centered_randomMatrixProd_opNorm`: for every $p \ge 2$ and $\alpha > 1$, the
infinite product of standard Gaussian distributions $\mathcal{N}(0, 1)$ on
$\Omega = (\mathrm{Fin}\, p \times \mathbb{N} \times \mathbb{N}) \to \mathbb{R}$ carries an array
`A : Fin p → ℕ → ℕ → Ω → ℝ` of mutually independent standard Gaussian entries jointly satisfying all
hypotheses of `tendstoInProbBalanced_centered_randomMatrixProd_opNorm`, so the normalized
$\ell^\infty \to \ell^\infty$ operator norm of `randomMatrixProd A` converges in probability along
balanced dimension regimes to $\sqrt{2 / \pi}$. -/
theorem exists_gaussian_randomMatrixProd_witness {p : ℕ} (hp : 2 ≤ p) {α : ℝ} (hα : 1 < α) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A : Fin p → ℕ → ℕ → Ω → ℝ),
      (∀ r i j, HasLaw (A r i j) (gaussianReal 0 1) μ) ∧
      iIndepFun (fun q : Fin p × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2) μ ∧
      (∀ r i j, IdentDistrib (A r i j) (A r 0 0) μ μ) ∧
      (∀ r, ∫ ω, A r 0 0 ω ∂μ = 0) ∧
      (∀ r, ∫ ω, (A r 0 0 ω) ^ 2 ∂μ = 1) ∧
      (∀ r : Fin p, r.1 < p - 1 → MemLp (A r 0 0) (ENNReal.ofReal (4 * α)) μ) ∧
      MemLp (A ⟨p - 1, by omega⟩ 0 0) (ENNReal.ofReal (2 * α)) μ ∧
      TendstoInProbBalanced μ
        (fun (dims : Fin (p + 1) → ℕ) ω ↦
          (dims ⟨p, Nat.lt_succ_self p⟩ : ℝ)⁻¹ *
            (∏ r : Fin (p - 1), (dims ⟨r.1 + 1, by omega⟩ : ℝ)) ^ (-(1 / 2 : ℝ)) *
            ‖randomMatrixProd A dims ω‖)
        (fun _ ↦ Real.sqrt (2 / Real.pi)) := by
  let Ω : Type := (Fin p × ℕ × ℕ) → ℝ
  let μ : Measure Ω := Measure.infinitePi fun _ : Fin p × ℕ × ℕ ↦ gaussianReal 0 1
  let A : Fin p → ℕ → ℕ → Ω → ℝ := fun r i j ω ↦ ω (r, i, j)
  refine ⟨Ω, inferInstance, μ, inferInstance, A, ?_⟩
  have hlaw : ∀ r i j, HasLaw (A r i j) (gaussianReal 0 1) μ := fun r i j ↦
    (measurePreserving_eval_infinitePi
      (fun _ : Fin p × ℕ × ℕ ↦ gaussianReal 0 1) (r, i, j)).hasLaw
  have hindep : iIndepFun (fun q : Fin p × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2) μ :=
    iIndepFun_infinitePi (P := fun _ : Fin p × ℕ × ℕ ↦ gaussianReal 0 1)
      (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hiid : ∀ r i j, IdentDistrib (A r i j) (A r 0 0) μ μ := fun r i j ↦
    ⟨(hlaw r i j).aemeasurable, (hlaw r 0 0).aemeasurable,
      (hlaw r i j).map_eq.trans (hlaw r 0 0).map_eq.symm⟩
  have hmean : ∀ r, ∫ ω, A r 0 0 ω ∂μ = 0 := fun r ↦
    (hlaw r 0 0).integral_eq.trans integral_id_gaussianReal
  have hvar : ∀ r, ∫ ω, (A r 0 0 ω) ^ 2 ∂μ = 1 := fun r ↦ by
    have hsq := (hlaw r 0 0).integral_comp (f := fun x : ℝ ↦ x ^ 2)
      ((memLp_id_gaussianReal 2).integrable_sq.aestronglyMeasurable)
    have hval : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
      rw [TauCeti.Probability.integral_sq_gaussianReal]; norm_num
    exact hsq.trans hval
  have hmom_init : ∀ r : Fin p, r.1 < p - 1 →
      MemLp (A r 0 0) (ENNReal.ofReal (4 * α)) μ := fun r _ ↦
    (hlaw r 0 0).memLp (memLp_id_gaussianReal (Real.toNNReal (4 * α)))
  have hmom_last : MemLp (A ⟨p - 1, by omega⟩ 0 0) (ENNReal.ofReal (2 * α)) μ :=
    (hlaw ⟨p - 1, by omega⟩ 0 0).memLp (memLp_id_gaussianReal (Real.toNNReal (2 * α)))
  exact ⟨hlaw, hindep, hiid, hmean, hvar, hmom_init, hmom_last,
    tendstoInProbBalanced_centered_randomMatrixProd_opNorm hp hα hindep hiid hmean hvar
      hmom_init hmom_last⟩

end GaussianWitness

end Papers.arxiv_2502_06711
