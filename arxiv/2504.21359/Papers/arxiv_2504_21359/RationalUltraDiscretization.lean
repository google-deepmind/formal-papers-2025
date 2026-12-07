module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Kondo, Sachiko Nakajima, Makiko
   Sasada, "Ultra-Discretization of Yang-Baxter Maps, Probability Distributions and Independence
   Preserving Property", arXiv:2504.21359 (v3), https://arxiv.org/abs/2504.21359v3, DOI:
   https://doi.org/10.3842/SIGMA.2025.084. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2504_21359.ModelDefs

import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ultra-Discretization of Subtraction-Free Rational Maps and Yang--Baxter Families

This module formalizes the abstract zero-temperature / tropical limit theory for subtraction-free
rational maps and parametrized Yang--Baxter families for Kondo, Nakajima, and Sasada
(`arXiv:2504.21359v3`), under standard Lean axioms:

1. Concrete binomial rational tropicalization and the classical identity `F_{Ga,⋆} = F_Exp`.
2. Global `O(ε)` sandwich bounds and uniform convergence of `S_ε⁻¹ ∘ f ∘ S_ε` to `f_⋆` as `ε ↓ 0`
   on `ℝⁿ`, on `ℝ₊ⁿ`, on compact subsets, and for two-variable and parametrized four-variable
   rational map pairs.
3. Non-injectivity of `f ↦ f_⋆` on distinct unit-coefficient positive polynomials and the
   `(max, +)` zero-temperature limit under `S_{-ε}`.
4. Conjugation invariance of set-theoretic Yang--Baxter and unitary maps, preservation of the
   Yang--Baxter, unitary, parametrized Yang--Baxter, and reversible Yang--Baxter properties under
   ultra-discretization, and loss of parameter dependence when positive parameters are specialized
   into `ℝ₊(x, y)` prior to tropicalization.

## Main declarations

* `Papers.arxiv_2504_21359.trop_ax_pow_add_by_pow_div`,
  `Papers.arxiv_2504_21359.tropPair2_fGaRat`
* `Papers.arxiv_2504_21359.exists_bound_tropUnscale_comp_posPoly`,
  `Papers.arxiv_2504_21359.exists_bound_tropUnscale_comp_posRatFunc`,
  `Papers.arxiv_2504_21359.tendstoUniformly_tropUnscale_comp_posRatFunc`,
  `Papers.arxiv_2504_21359.tendstoUniformlyOn_pos_tropUnscale_comp_posRatFunc`,
  `Papers.arxiv_2504_21359.tendstoUniformlyOn_compact_tropUnscale_comp_posRatFunc`,
  `Papers.arxiv_2504_21359.tendstoUniformly_tropPair2`,
  `Papers.arxiv_2504_21359.tendstoUniformly_tropParamPair`
* `Papers.arxiv_2504_21359.exists_posPoly_ne_trop_eq`,
  `Papers.arxiv_2504_21359.exists_posRatFunc_ne_trop_eq`,
  `Papers.arxiv_2504_21359.tendstoUniformly_tropUnscale_neg_comp_posRatFunc`
* `Papers.arxiv_2504_21359.isQYBESolution_conj_equiv`,
  `Papers.arxiv_2504_21359.isUnitary_conj_equiv`,
  `Papers.arxiv_2504_21359.isQYBESolution_tropPair2_of_evalPair2`,
  `Papers.arxiv_2504_21359.isUnitary_tropPair2_of_evalPair2`,
  `Papers.arxiv_2504_21359.isParamYangBaxter_tropParamPair`,
  `Papers.arxiv_2504_21359.isReversibleParam_tropParamPair`,
  `Papers.arxiv_2504_21359.isReversibleYangBaxter_tropParamPair`
* `Papers.arxiv_2504_21359.hIIIBFixedRat`,
  `Papers.arxiv_2504_21359.tropPair2_hIIIBFixedRat`,
  `Papers.arxiv_2504_21359.hIIIBTrop_ne_swap`

## Source correspondence

* `sigma25-084.tex`:
  Section 1 (`F_{Ga,⋆} = F_Exp`, line 88) and Section 3.3 (line 643),
  Section 2.1 (Example 2.1 lines 128--131; Proposition 2.2 `\label{prop:zero-temp limit}` and
  compact-subset note lines 135--165; Remark 2.3 lines 167--174; Remark 2.4 lines 176--180;
  bijection conjugation and Proposition 2.5 lines 182--197; Proposition 2.6 `\label{prop:YBZL}`
  lines 214--224; Remark 2.7 lines 226--231).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_21359

open Filter Finset Set Topology

/-! ### 1. Binomial rational tropicalization and `F_{Ga,⋆} = F_Exp` -/

/-- Min-plus tropicalization of the subtraction-free rational function
`(a x^k + b y^l) / (c x^m + d y^r)` in `ℝ₊(x, y)` with `a, b, c, d > 0` equals
`min(k x, l y) - min(m x, r y)`. -/
theorem trop_ax_pow_add_by_pow_div {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (k l m r : ℕ) (x y : ℝ) :
    ((PosRatFunc.const ha * PosRatFunc.X 0 ^ k + PosRatFunc.const hb * PosRatFunc.X 1 ^ l) /
      (PosRatFunc.const hc * PosRatFunc.X 0 ^ m +
        PosRatFunc.const hd * PosRatFunc.X 1 ^ r)).trop (PosRatFunc.vec2 x y) =
      min ((k : ℝ) * x) ((l : ℝ) * y) - min ((m : ℝ) * x) ((r : ℝ) * y) := by
  simp

/-- The min-plus ultra-discretization of the Gamma map `F_Ga(x, y) = (x + y, x / y)` is the
piecewise-linear exponential map `F_Exp(x, y) = (min x y, x - y)`. -/
theorem tropPair2_fGaRat : tropPair2 fGaRat = fExpMap := by
  ext ⟨x, y⟩ <;> simp [fGaRat_def]

/-! ### 2. Global `O(ε)` sandwich bound and uniform zero-temperature convergence -/

private theorem exp_pow_nat (a : ℝ) (k : ℕ) : Real.exp a ^ k = Real.exp ((k : ℝ) * a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, Real.exp_add]

private theorem prod_tropScale_pow {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) (m : Fin n →₀ ℕ) :
    (∏ i : Fin n, tropScale ε (x i) ^ m i) =
      Real.exp (-ε⁻¹ * ∑ i : Fin n, (m i : ℝ) * x i) := by
  have hterm : ∀ i : Fin n, tropScale ε (x i) ^ m i = Real.exp (-ε⁻¹ * ((m i : ℝ) * x i)) :=
    fun i ↦ by
      rw [tropScale_def, exp_pow_nat]
      congr 1
      ring
  simp_rw [hterm, ← Real.exp_sum, ← Finset.mul_sum]

private theorem abs_le_max_abs_of_Icc {a b u : ℝ} (ha : a ≤ u) (hb : u ≤ b) :
    |u| ≤ max |a| |b| := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h1 : -|a| ≤ a := neg_abs_le a
    have h2 : |a| ≤ max |a| |b| := le_max_left _ _
    linarith
  · exact hb.trans ((le_abs_self b).trans (le_max_right _ _))

/-- Global `O(ε)` zero-temperature sandwich bound for positive polynomials: for every
`P : PosPoly n`, there exists `C ≥ 0` independent of `ε` and `x` such that
`|(S_ε⁻¹ ∘ P ∘ S_ε)(x) - P_⋆(x)| ≤ C * ε` for all `ε > 0` and `x ∈ ℝⁿ`. -/
theorem exists_bound_tropUnscale_comp_posPoly {n : ℕ} (P : PosPoly n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ x : Fin n → ℝ,
      |tropUnscale ε (P.eval (fun i ↦ tropScale ε (x i))) - P.trop x| ≤ C * ε := by
  let cMin : ℝ := P.toPoly.support.inf' P.support_nonempty P.toPoly.coeff
  let cMax : ℝ := ∑ m ∈ P.toPoly.support, P.toPoly.coeff m
  have hcMin_pos : 0 < cMin :=
    (Finset.lt_inf'_iff P.support_nonempty).mpr fun m hm ↦ P.coeff_pos_of_mem_support hm
  refine ⟨max |Real.log cMin| |Real.log cMax|, le_max_of_le_left (abs_nonneg _), ?_⟩
  intro ε hε x
  let S : ℝ := ∑ m ∈ P.toPoly.support,
    P.toPoly.coeff m * Real.exp (-ε⁻¹ * ((∑ i, (m i : ℝ) * x i) - P.trop x))
  have heval : P.eval (fun i ↦ tropScale ε (x i)) = Real.exp (-ε⁻¹ * P.trop x) * S := by
    rw [PosPoly.eval_def, MvPolynomial.eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [prod_tropScale_pow]
    have hexp : -ε⁻¹ * ∑ i, (m i : ℝ) * x i =
        (-ε⁻¹ * P.trop x) + (-ε⁻¹ * ((∑ i, (m i : ℝ) * x i) - P.trop x)) := by ring
    rw [hexp, Real.exp_add]
    ring
  obtain ⟨m₀, hm₀, hm₀_eq⟩ :=
    Finset.exists_mem_eq_inf' P.support_nonempty fun m ↦ ∑ i, (m i : ℝ) * x i
  have hm₀_trop : (∑ i, (m₀ i : ℝ) * x i) = P.trop x := by
    rw [PosPoly.trop_def]
    exact hm₀_eq.symm
  have hcMin_le_S : cMin ≤ S := by
    have hle_coeff : cMin ≤ P.toPoly.coeff m₀ := Finset.inf'_le P.toPoly.coeff hm₀
    have hle_sum : P.toPoly.coeff m₀ *
        Real.exp (-ε⁻¹ * ((∑ i, (m₀ i : ℝ) * x i) - P.trop x)) ≤ S :=
      Finset.single_le_sum
        (f := fun m : Fin n →₀ ℕ ↦
          P.toPoly.coeff m * Real.exp (-ε⁻¹ * ((∑ i, (m i : ℝ) * x i) - P.trop x)))
        (fun m _ ↦ mul_nonneg (P.coeff_nonneg m) (Real.exp_nonneg _)) hm₀
    rw [hm₀_trop, sub_self, mul_zero, Real.exp_zero, mul_one] at hle_sum
    exact hle_coeff.trans hle_sum
  have hS_pos : 0 < S := hcMin_pos.trans_le hcMin_le_S
  have hS_le_cMax : S ≤ cMax := by
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hdiff : 0 ≤ (∑ i, (m i : ℝ) * x i) - P.trop x := by
      rw [sub_nonneg, PosPoly.trop_def]
      exact Finset.inf'_le (fun m' ↦ ∑ i, (m' i : ℝ) * x i) hm
    have hexp_le : Real.exp (-ε⁻¹ * ((∑ i, (m i : ℝ) * x i) - P.trop x)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr hε.le)) hdiff
    calc P.toPoly.coeff m * Real.exp (-ε⁻¹ * ((∑ i, (m i : ℝ) * x i) - P.trop x))
        ≤ P.toPoly.coeff m * 1 := mul_le_mul_of_nonneg_left hexp_le (P.coeff_nonneg m)
      _ = P.toPoly.coeff m := mul_one _
  have hdiff_eq :
      tropUnscale ε (P.eval (fun i ↦ tropScale ε (x i))) - P.trop x = -ε * Real.log S := by
    rw [heval, tropUnscale_def, Real.log_mul (Real.exp_pos _).ne' hS_pos.ne', Real.log_exp]
    have hcancel : -ε * (-ε⁻¹ * P.trop x) = P.trop x := by
      field_simp [hε.ne']
    linarith
  rw [hdiff_eq, abs_mul, abs_neg, abs_of_pos hε, mul_comm ε]
  exact mul_le_mul_of_nonneg_right
    (abs_le_max_abs_of_Icc (Real.log_le_log hcMin_pos hcMin_le_S)
      (Real.log_le_log hS_pos hS_le_cMax))
    hε.le

private theorem tropUnscale_div (ε : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    tropUnscale ε (a / b) = tropUnscale ε a - tropUnscale ε b := by
  rw [tropUnscale_def, tropUnscale_def, tropUnscale_def, Real.log_div ha.ne' hb.ne']
  ring

/-- Global `O(ε)` zero-temperature bound for subtraction-free rational functions: for every
`f : PosRatFunc n`, there exists `C ≥ 0` such that
`|(S_ε⁻¹ ∘ f ∘ S_ε)(x) - f_⋆(x)| ≤ C * ε` for all `ε > 0` and `x ∈ ℝⁿ`. -/
theorem exists_bound_tropUnscale_comp_posRatFunc {n : ℕ} (f : PosRatFunc n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ x : Fin n → ℝ,
      |tropUnscale ε (f.eval (fun i ↦ tropScale ε (x i))) - f.trop x| ≤ C * ε :=
  Quotient.inductionOn f fun ⟨P, Q⟩ ↦ by
    obtain ⟨C₁, hC₁, hb₁⟩ := exists_bound_tropUnscale_comp_posPoly P
    obtain ⟨C₂, hC₂, hb₂⟩ := exists_bound_tropUnscale_comp_posPoly Q
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun ε hε x ↦ ?_⟩
    have hx : ∀ i : Fin n, 0 < tropScale ε (x i) := fun i ↦ tropScale_pos ε (x i)
    rw [PosRatFunc.mk_eq_quotient, PosRatFunc.eval_mk P Q hx, PosRatFunc.trop_mk,
      tropUnscale_div ε (P.eval_pos hx) (Q.eval_pos hx)]
    have hrew :
        (tropUnscale ε (P.eval (fun i ↦ tropScale ε (x i))) -
            tropUnscale ε (Q.eval (fun i ↦ tropScale ε (x i)))) - (P.trop x - Q.trop x) =
          (tropUnscale ε (P.eval (fun i ↦ tropScale ε (x i))) - P.trop x) -
            (tropUnscale ε (Q.eval (fun i ↦ tropScale ε (x i))) - Q.trop x) := by ring
    rw [hrew]
    calc |(tropUnscale ε (P.eval (fun i ↦ tropScale ε (x i))) - P.trop x) -
            (tropUnscale ε (Q.eval (fun i ↦ tropScale ε (x i))) - Q.trop x)|
        ≤ |tropUnscale ε (P.eval (fun i ↦ tropScale ε (x i))) - P.trop x| +
            |tropUnscale ε (Q.eval (fun i ↦ tropScale ε (x i))) - Q.trop x| := abs_sub _ _
      _ ≤ C₁ * ε + C₂ * ε := add_le_add (hb₁ hε x) (hb₂ hε x)
      _ = (C₁ + C₂) * ε := by ring

/-- Uniform convergence of `S_ε⁻¹ ∘ f ∘ S_ε` to `f_⋆` on all of `ℝⁿ` as `ε ↓ 0` for any
`f : PosRatFunc n`. -/
theorem tendstoUniformly_tropUnscale_comp_posRatFunc {n : ℕ} (f : PosRatFunc n) :
    TendstoUniformly
      (fun ε (x : Fin n → ℝ) ↦ tropUnscale ε (f.eval (fun i ↦ tropScale ε (x i))))
      f.trop (𝓝[>] (0 : ℝ)) := by
  rw [Metric.tendstoUniformly_iff]
  obtain ⟨C, hC, hbound⟩ := exists_bound_tropUnscale_comp_posRatFunc f
  intro δ hδ
  have hC1 : 0 < C + 1 := by linarith
  have hε₀ : 0 < δ / (C + 1) := div_pos hδ hC1
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε₀] with ε hball (hpos : 0 < ε) x
  have hlt : ε < δ / (C + 1) := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hpos] using hball
  rw [Real.dist_eq, abs_sub_comm]
  calc |tropUnscale ε (f.eval (fun i ↦ tropScale ε (x i))) - f.trop x|
      ≤ C * ε := hbound hpos x
    _ < (C + 1) * ε := mul_lt_mul_of_pos_right (lt_add_one C) hpos
    _ < (C + 1) * (δ / (C + 1)) := mul_lt_mul_of_pos_left hlt hC1
    _ = δ := mul_div_cancel₀ δ hC1.ne'

/-- Uniform convergence of `S_ε⁻¹ ∘ f ∘ S_ε` to `f_⋆` on the positive orthant `ℝ₊ⁿ` as `ε ↓ 0`. -/
theorem tendstoUniformlyOn_pos_tropUnscale_comp_posRatFunc {n : ℕ} (f : PosRatFunc n) :
    TendstoUniformlyOn
      (fun ε (x : Fin n → ℝ) ↦ tropUnscale ε (f.eval (fun i ↦ tropScale ε (x i))))
      f.trop (𝓝[>] (0 : ℝ)) {x : Fin n → ℝ | ∀ i, 0 < x i} :=
  (tendstoUniformly_tropUnscale_comp_posRatFunc f).tendstoUniformlyOn

/-- Uniform convergence of `S_ε⁻¹ ∘ f ∘ S_ε` to `f_⋆` on every compact subset `K ⊆ ℝⁿ`
(and in particular every compact subset of `ℝ₊ⁿ`) as `ε ↓ 0`. -/
theorem tendstoUniformlyOn_compact_tropUnscale_comp_posRatFunc {n : ℕ} (f : PosRatFunc n) :
    ∀ K : Set (Fin n → ℝ), IsCompact K →
      TendstoUniformlyOn
        (fun ε (x : Fin n → ℝ) ↦ tropUnscale ε (f.eval (fun i ↦ tropScale ε (x i))))
        f.trop (𝓝[>] (0 : ℝ)) K :=
  fun _ _ ↦ (tendstoUniformly_tropUnscale_comp_posRatFunc f).tendstoUniformlyOn

private theorem tendstoUniformly_prodMk_same {ι α β γ : Type*} [PseudoMetricSpace β]
    [PseudoMetricSpace γ] {F₁ : ι → α → β} {F₂ : ι → α → γ} {f₁ : α → β} {f₂ : α → γ}
    {l : Filter ι} (h₁ : TendstoUniformly F₁ f₁ l) (h₂ : TendstoUniformly F₂ f₂ l) :
    TendstoUniformly (fun i x ↦ (F₁ i x, F₂ i x)) (fun x ↦ (f₁ x, f₂ x)) l := by
  rw [Metric.tendstoUniformly_iff] at h₁ h₂ ⊢
  intro δ hδ
  filter_upwards [h₁ δ hδ, h₂ δ hδ] with i hi₁ hi₂ x
  exact max_lt (hi₁ x) (hi₂ x)

private theorem coe_vec2_tropScale (ε x y : ℝ) :
    (fun i : Fin 2 ↦
        (PosRatFunc.vec2 (⟨tropScale ε x, tropScale_pos ε x⟩ : PosReal)
          ⟨tropScale ε y, tropScale_pos ε y⟩ i).1) =
      fun i : Fin 2 ↦ tropScale ε (PosRatFunc.vec2 x y i) := by
  ext i
  fin_cases i <;> simp

private theorem coe_vec4_tropScale (ε x y α β : ℝ) :
    (fun i : Fin 4 ↦
        (PosRatFunc.vec4 (⟨tropScale ε x, tropScale_pos ε x⟩ : PosReal)
          ⟨tropScale ε y, tropScale_pos ε y⟩
          ⟨tropScale ε α, tropScale_pos ε α⟩
          ⟨tropScale ε β, tropScale_pos ε β⟩ i).1) =
      fun i : Fin 4 ↦ tropScale ε (PosRatFunc.vec4 x y α β i) := by
  ext i
  fin_cases i <;> simp

/-- Uniform convergence of the conjugated positive-orthant pair map `S_ε⁻¹ ∘ evalPair2 f ∘ S_ε`
to `tropPair2 f` on `ℝ × ℝ` as `ε ↓ 0`. -/
theorem tendstoUniformly_tropPair2 (f : PosRatFunc 2 × PosRatFunc 2) :
    TendstoUniformly
      (fun ε (p : ℝ × ℝ) ↦
        let q := evalPair2 f
          (⟨tropScale ε p.1, tropScale_pos ε p.1⟩, ⟨tropScale ε p.2, tropScale_pos ε p.2⟩)
        (tropUnscale ε q.1.1, tropUnscale ε q.2.1))
      (tropPair2 f) (𝓝[>] (0 : ℝ)) := by
  have hfun : (fun ε (p : ℝ × ℝ) ↦
        let q := evalPair2 f
          (⟨tropScale ε p.1, tropScale_pos ε p.1⟩, ⟨tropScale ε p.2, tropScale_pos ε p.2⟩)
        (tropUnscale ε q.1.1, tropUnscale ε q.2.1)) =
      fun ε p ↦
        (tropUnscale ε (f.1.eval fun i ↦ tropScale ε (PosRatFunc.vec2 p.1 p.2 i)),
         tropUnscale ε (f.2.eval fun i ↦ tropScale ε (PosRatFunc.vec2 p.1 p.2 i))) := by
    ext ε p <;> simp [evalPair2_apply, coe_vec2_tropScale]
  have hlim : tropPair2 f = fun p : ℝ × ℝ ↦
      (f.1.trop (PosRatFunc.vec2 p.1 p.2), f.2.trop (PosRatFunc.vec2 p.1 p.2)) :=
    funext (tropPair2_apply f)
  rw [hfun, hlim]
  exact tendstoUniformly_prodMk_same
    ((tendstoUniformly_tropUnscale_comp_posRatFunc f.1).comp
      fun p : ℝ × ℝ ↦ PosRatFunc.vec2 p.1 p.2)
    ((tendstoUniformly_tropUnscale_comp_posRatFunc f.2).comp
      fun p : ℝ × ℝ ↦ PosRatFunc.vec2 p.1 p.2)

/-- Uniform convergence of `S_ε⁻¹ ∘ evalPair2 f ∘ S_ε` to `tropPair2 f` on any subset
`K ⊆ ℝ × ℝ` as `ε ↓ 0`. -/
theorem tendstoUniformlyOn_tropPair2 (f : PosRatFunc 2 × PosRatFunc 2) (K : Set (ℝ × ℝ)) :
    TendstoUniformlyOn
      (fun ε (p : ℝ × ℝ) ↦
        let q := evalPair2 f
          (⟨tropScale ε p.1, tropScale_pos ε p.1⟩, ⟨tropScale ε p.2, tropScale_pos ε p.2⟩)
        (tropUnscale ε q.1.1, tropUnscale ε q.2.1))
      (tropPair2 f) (𝓝[>] (0 : ℝ)) K :=
  (tendstoUniformly_tropPair2 f).tendstoUniformlyOn

/-- Uniform convergence of the simultaneously parameter-and-state scaled rational family
`S_ε⁻¹ ∘ evalParamPair f (S_ε α) (S_ε β) ∘ S_ε` to `tropParamPair f α β` on `ℝ × ℝ` as `ε ↓ 0`. -/
theorem tendstoUniformly_tropParamPair (f : PosRatFunc 4 × PosRatFunc 4) (α β : ℝ) :
    TendstoUniformly
      (fun ε (p : ℝ × ℝ) ↦
        let q := evalParamPair f ⟨tropScale ε α, tropScale_pos ε α⟩
          ⟨tropScale ε β, tropScale_pos ε β⟩
          (⟨tropScale ε p.1, tropScale_pos ε p.1⟩, ⟨tropScale ε p.2, tropScale_pos ε p.2⟩)
        (tropUnscale ε q.1.1, tropUnscale ε q.2.1))
      (tropParamPair f α β) (𝓝[>] (0 : ℝ)) := by
  have hfun : (fun ε (p : ℝ × ℝ) ↦
        let q := evalParamPair f ⟨tropScale ε α, tropScale_pos ε α⟩
          ⟨tropScale ε β, tropScale_pos ε β⟩
          (⟨tropScale ε p.1, tropScale_pos ε p.1⟩, ⟨tropScale ε p.2, tropScale_pos ε p.2⟩)
        (tropUnscale ε q.1.1, tropUnscale ε q.2.1)) =
      fun ε p ↦
        (tropUnscale ε (f.1.eval fun i ↦ tropScale ε (PosRatFunc.vec4 p.1 p.2 α β i)),
         tropUnscale ε (f.2.eval fun i ↦ tropScale ε (PosRatFunc.vec4 p.1 p.2 α β i))) := by
    ext ε p <;> simp [evalParamPair_apply, coe_vec4_tropScale]
  have hlim : tropParamPair f α β = fun p : ℝ × ℝ ↦
      (f.1.trop (PosRatFunc.vec4 p.1 p.2 α β), f.2.trop (PosRatFunc.vec4 p.1 p.2 α β)) :=
    funext (tropParamPair_apply f α β)
  rw [hfun, hlim]
  exact tendstoUniformly_prodMk_same
    ((tendstoUniformly_tropUnscale_comp_posRatFunc f.1).comp
      fun p : ℝ × ℝ ↦ PosRatFunc.vec4 p.1 p.2 α β)
    ((tendstoUniformly_tropUnscale_comp_posRatFunc f.2).comp
      fun p : ℝ × ℝ ↦ PosRatFunc.vec4 p.1 p.2 α β)

/-- Uniform convergence of `S_ε⁻¹ ∘ evalParamPair f (S_ε α) (S_ε β) ∘ S_ε` to
`tropParamPair f α β` on any subset `K ⊆ ℝ × ℝ` as `ε ↓ 0`. -/
theorem tendstoUniformlyOn_tropParamPair (f : PosRatFunc 4 × PosRatFunc 4) (α β : ℝ)
    (K : Set (ℝ × ℝ)) :
    TendstoUniformlyOn
      (fun ε (p : ℝ × ℝ) ↦
        let q := evalParamPair f ⟨tropScale ε α, tropScale_pos ε α⟩
          ⟨tropScale ε β, tropScale_pos ε β⟩
          (⟨tropScale ε p.1, tropScale_pos ε p.1⟩, ⟨tropScale ε p.2, tropScale_pos ε p.2⟩)
        (tropUnscale ε q.1.1, tropUnscale ε q.2.1))
      (tropParamPair f α β) (𝓝[>] (0 : ℝ)) K :=
  (tendstoUniformly_tropParamPair f α β).tendstoUniformlyOn

/-! ### 3. Non-injectivity of tropicalization and `(max, +)` scaling (`S_{-ε}`) -/

/-- Tropicalization `P ↦ P_⋆` is not injective even on unit-coefficient positive polynomials:
`P(x, y) = x^2 + x y + y^2` and `Q(x, y) = x^2 + y^2` are distinct elements of `PosPoly 2` whose
nonzero coefficients are all equal to `1`, yet `P_⋆ = Q_⋆`. -/
theorem exists_posPoly_ne_trop_eq :
    ∃ P Q : PosPoly 2, P ≠ Q ∧
      (∀ m ∈ P.toPoly.support, P.toPoly.coeff m = 1) ∧
      (∀ m ∈ Q.toPoly.support, Q.toPoly.coeff m = 1) ∧
      P.trop = Q.trop := by
  let P : PosPoly 2 := PosPoly.X 0 ^ 2 + PosPoly.X 0 * PosPoly.X 1 + PosPoly.X 1 ^ 2
  let Q : PosPoly 2 := PosPoly.X 0 ^ 2 + PosPoly.X 1 ^ 2
  refine ⟨P, Q, ?_, ?_, ?_, ?_⟩
  · intro hPQ
    have hev : P.eval (fun _ ↦ 1) = Q.eval (fun _ ↦ 1) := congrArg (PosPoly.eval · fun _ ↦ 1) hPQ
    simp only [P, Q, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_pow, PosPoly.eval_X] at hev
    norm_num at hev
  · intro m hm
    classical
    let m₂₀ : Fin 2 →₀ ℕ := Finsupp.single 0 2
    let m₁₁ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    let m₀₂ : Fin 2 →₀ ℕ := Finsupp.single 1 2
    have hP_poly : P.toPoly = MvPolynomial.monomial m₂₀ 1 +
        MvPolynomial.monomial m₁₁ 1 + MvPolynomial.monomial m₀₂ 1 := by
      simp only [P, m₂₀, m₁₁, m₀₂, PosPoly.toPoly_add, PosPoly.toPoly_mul, PosPoly.toPoly_pow,
        PosPoly.toPoly_X, MvPolynomial.X_pow_eq_monomial]
      have h11 : (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) =
          MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
        rw [← pow_one (MvPolynomial.X (0 : Fin 2)), ← pow_one (MvPolynomial.X (1 : Fin 2)),
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, mul_one]
      rw [h11]
    have hne := MvPolynomial.mem_support_iff.mp hm
    rw [hP_poly] at hne ⊢
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      MvPolynomial.coeff_monomial] at hne ⊢
    have h20 : m₂₀ 0 = 2 := by simp [m₂₀]
    have h11 : m₁₁ 0 = 1 := by simp [m₁₁]
    have h02 : m₀₂ 0 = 0 := by simp [m₀₂]
    have hb20 : m₁₁ ≠ m₂₀ := fun h ↦ by have h0 := congrArg (· 0) h; omega
    have hc20 : m₀₂ ≠ m₂₀ := fun h ↦ by have h0 := congrArg (· 0) h; omega
    have hc11 : m₀₂ ≠ m₁₁ := fun h ↦ by have h0 := congrArg (· 0) h; omega
    by_cases ha : m₂₀ = m
    · subst ha; simp [hb20, hc20]
    · by_cases hb : m₁₁ = m
      · subst hb; simp [ha, hc11]
      · by_cases hc : m₀₂ = m
        · simp [ha, hb, hc]
        · exact absurd (by simp [ha, hb, hc]) hne
  · intro m hm
    classical
    let m₂₀ : Fin 2 →₀ ℕ := Finsupp.single 0 2
    let m₀₂ : Fin 2 →₀ ℕ := Finsupp.single 1 2
    have hQ_poly : Q.toPoly = MvPolynomial.monomial m₂₀ 1 + MvPolynomial.monomial m₀₂ 1 := by
      simp only [Q, m₂₀, m₀₂, PosPoly.toPoly_add, PosPoly.toPoly_pow, PosPoly.toPoly_X,
        MvPolynomial.X_pow_eq_monomial]
    have hne := MvPolynomial.mem_support_iff.mp hm
    rw [hQ_poly] at hne ⊢
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      MvPolynomial.coeff_monomial] at hne ⊢
    have h20 : m₂₀ 0 = 2 := by simp [m₂₀]
    have h02 : m₀₂ 0 = 0 := by simp [m₀₂]
    have hc20 : m₀₂ ≠ m₂₀ := fun h ↦ by have h0 := congrArg (· 0) h; omega
    by_cases ha : m₂₀ = m
    · subst ha; simp [hc20]
    · by_cases hc : m₀₂ = m
      · simp [ha, hc]
      · exact absurd (by simp [ha, hc]) hne
  · ext v
    simp only [P, Q, PosPoly.trop_add, PosPoly.trop_mul, PosPoly.trop_pow, PosPoly.trop_X]
    push_cast
    rcases le_total (v 0) (v 1) with hle | hle
    · have hmid : min (2 * v 0) (v 0 + v 1) = 2 * v 0 := min_eq_left (by linarith)
      rw [hmid]
    · rw [min_eq_right (le_min (by linarith) (by linarith)), min_eq_right (by linarith)]

/-- Non-injectivity of `f ↦ f_⋆` on the subtraction-free rational semifield `PosRatFunc 2`. -/
theorem exists_posRatFunc_ne_trop_eq :
    ∃ f g : PosRatFunc 2, f ≠ g ∧ f.trop = g.trop := by
  obtain ⟨P, Q, hPQ, -, -, htrop⟩ := exists_posPoly_ne_trop_eq
  refine ⟨PosRatFunc.mk P 1, PosRatFunc.mk Q 1, ?_, ?_⟩
  · intro heq
    rw [PosRatFunc.mk_eq_iff, mul_one, mul_one] at heq
    exact hPQ heq
  · ext v
    simp [htrop]

/-- Replacing `S_ε` by `S_{-ε}` yields uniform convergence of `S_{-ε}⁻¹ ∘ f ∘ S_{-ε}` to the
`(max, +)` ultra-discretization `f_{max}` on `ℝⁿ` as `ε ↓ 0`. -/
theorem tendstoUniformly_tropUnscale_neg_comp_posRatFunc {n : ℕ} (f : PosRatFunc n) :
    TendstoUniformly
      (fun ε (x : Fin n → ℝ) ↦ tropUnscale (-ε) (f.eval (fun i ↦ tropScale (-ε) (x i))))
      f.tropMax (𝓝[>] (0 : ℝ)) := by
  have hfun : (fun ε (x : Fin n → ℝ) ↦ tropUnscale (-ε) (f.eval fun i ↦ tropScale (-ε) (x i))) =
      fun ε x ↦ -tropUnscale ε (f.eval fun i ↦ tropScale ε (-x i)) := by
    ext ε x
    have hscale : (fun i : Fin n ↦ tropScale (-ε) (x i)) = fun i ↦ tropScale ε (-x i) := by
      ext i
      rw [tropScale_def, tropScale_def, neg_inv]
      ring_nf
    rw [hscale, tropUnscale_def, tropUnscale_def]
    ring
  have hlim : f.tropMax = fun x : Fin n → ℝ ↦ -(f.trop fun i ↦ -x i) :=
    funext (PosRatFunc.tropMax_def f)
  rw [hfun, hlim]
  exact uniformContinuous_neg.comp_tendstoUniformly
    ((tendstoUniformly_tropUnscale_comp_posRatFunc f).comp
      fun (x : Fin n → ℝ) (i : Fin n) ↦ -x i)

/-! ### 4. Bijection conjugation and Yang--Baxter preservation under ultra-discretization -/

private theorem map12_conj_apply {X Y : Type*} (H : X × X → X × X) (e : Y ≃ X) (u v w : X) :
    YangBaxter.map12 (Prod.map e.symm e.symm ∘ H ∘ Prod.map e e) (e.symm u, e.symm v, e.symm w) =
      (e.symm (YangBaxter.map12 H (u, v, w)).1, e.symm (YangBaxter.map12 H (u, v, w)).2.1,
        e.symm (YangBaxter.map12 H (u, v, w)).2.2) := by
  simp [YangBaxter.map12_apply]

private theorem map13_conj_apply {X Y : Type*} (H : X × X → X × X) (e : Y ≃ X) (u v w : X) :
    YangBaxter.map13 (Prod.map e.symm e.symm ∘ H ∘ Prod.map e e) (e.symm u, e.symm v, e.symm w) =
      (e.symm (YangBaxter.map13 H (u, v, w)).1, e.symm (YangBaxter.map13 H (u, v, w)).2.1,
        e.symm (YangBaxter.map13 H (u, v, w)).2.2) := by
  simp [YangBaxter.map13_apply]

private theorem map23_conj_apply {X Y : Type*} (H : X × X → X × X) (e : Y ≃ X) (u v w : X) :
    YangBaxter.map23 (Prod.map e.symm e.symm ∘ H ∘ Prod.map e e) (e.symm u, e.symm v, e.symm w) =
      (e.symm (YangBaxter.map23 H (u, v, w)).1, e.symm (YangBaxter.map23 H (u, v, w)).2.1,
        e.symm (YangBaxter.map23 H (u, v, w)).2.2) := by
  simp [YangBaxter.map23_apply]

private theorem swap_conj_swap_conj_apply {X Y : Type*} (H₁ H₂ : X × X → X × X) (e : Y ≃ X)
    (x y : Y) :
    Prod.swap ((Prod.map e.symm e.symm ∘ H₂ ∘ Prod.map e e)
        (Prod.swap ((Prod.map e.symm e.symm ∘ H₁ ∘ Prod.map e e) (x, y)))) =
      Prod.map e.symm e.symm (Prod.swap (H₂ (Prod.swap (H₁ (e x, e y))))) := by
  have h1 : (Prod.map e.symm e.symm ∘ H₁ ∘ Prod.map e e) (x, y) =
      (e.symm (H₁ (e x, e y)).1, e.symm (H₁ (e x, e y)).2) := rfl
  rw [h1, Prod.swap_prod_mk]
  have h2 : Prod.map e e (e.symm (H₁ (e x, e y)).2, e.symm (H₁ (e x, e y)).1) =
      Prod.swap (H₁ (e x, e y)) := by
    ext <;> simp
  simp [Function.comp_apply, h2]
  rfl

/-- Conjugating a set-theoretic Yang--Baxter map `F : X × X → X × X` componentwise by an
equivalence `e : Y ≃ X` yields a Yang--Baxter map on `Y × Y`. -/
theorem isQYBESolution_conj_equiv {X Y : Type*} {F : X × X → X × X}
    (hF : YangBaxter.IsQYBESolution F) (e : Y ≃ X) :
    YangBaxter.IsQYBESolution (Prod.map e.symm e.symm ∘ F ∘ Prod.map e e) := by
  rw [YangBaxter.isQYBESolution_iff_forall]
  intro x y z
  have hxyz : (x, y, z) = (e.symm (e x), e.symm (e y), e.symm (e z)) := by simp
  have h := YangBaxter.isQYBESolution_iff_forall F |>.mp hF (e x) (e y) (e z)
  conv_lhs => rw [hxyz, map23_conj_apply, map13_conj_apply, map12_conj_apply]
  conv_rhs => rw [hxyz, map12_conj_apply, map13_conj_apply, map23_conj_apply]
  rw [h]

/-- Conjugating a unitary map `F : X × X → X × X` componentwise by an equivalence `e : Y ≃ X`
yields a unitary map on `Y × Y`. -/
theorem isUnitary_conj_equiv {X Y : Type*} {F : X × X → X × X}
    (hF : YangBaxter.IsUnitary F) (e : Y ≃ X) :
    YangBaxter.IsUnitary (Prod.map e.symm e.symm ∘ F ∘ Prod.map e e) := by
  rw [YangBaxter.isUnitary_iff_forall]
  intro x y
  rw [swap_conj_swap_conj_apply, YangBaxter.isUnitary_iff_forall F |>.mp hF (e x) (e y)]
  simp

/-- Continuity of the ultra-discretized pair map `tropPair2 f : ℝ × ℝ → ℝ × ℝ`. -/
theorem continuous_tropPair2 (f : PosRatFunc 2 × PosRatFunc 2) : Continuous (tropPair2 f) := by
  have heq : tropPair2 f = fun p : ℝ × ℝ ↦
      (f.1.trop (PosRatFunc.vec2 p.1 p.2), f.2.trop (PosRatFunc.vec2 p.1 p.2)) :=
    funext (tropPair2_apply f)
  rw [heq]
  have hvec : Continuous (fun p : ℝ × ℝ ↦ PosRatFunc.vec2 p.1 p.2) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · simp only [Fin.zero_eta, PosRatFunc.vec2_zero]; exact continuous_fst
    · simp only [Fin.mk_one, PosRatFunc.vec2_one]; exact continuous_snd
  exact (f.1.continuous_trop.comp hvec).prodMk (f.2.continuous_trop.comp hvec)

/-- Continuity of the parametrized ultra-discretized map `tropParamPair f α β : ℝ × ℝ → ℝ × ℝ`. -/
theorem continuous_tropParamPair (f : PosRatFunc 4 × PosRatFunc 4) (α β : ℝ) :
    Continuous (tropParamPair f α β) := by
  have heq : tropParamPair f α β = fun p : ℝ × ℝ ↦
      (f.1.trop (PosRatFunc.vec4 p.1 p.2 α β), f.2.trop (PosRatFunc.vec4 p.1 p.2 α β)) :=
    funext (tropParamPair_apply f α β)
  rw [heq]
  have hvec : Continuous (fun p : ℝ × ℝ ↦ PosRatFunc.vec4 p.1 p.2 α β) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · simp only [Fin.zero_eta, PosRatFunc.vec4_zero]; exact continuous_fst
    · simp only [Fin.mk_one, PosRatFunc.vec4_one]; exact continuous_snd
    · simp only [Fin.reduceFinMk, PosRatFunc.vec4_two]; exact continuous_const
    · simp only [Fin.reduceFinMk, PosRatFunc.vec4_three]; exact continuous_const
  exact (f.1.continuous_trop.comp hvec).prodMk (f.2.continuous_trop.comp hvec)

private theorem tendsto_apply_of_tendstoUniformly {ι β γ : Type*} [TopologicalSpace β]
    [PseudoMetricSpace γ] {l : Filter ι} {F : ι → β → γ} {F₀ : β → γ}
    (hunif : TendstoUniformly F F₀ l) (hcont : Continuous F₀)
    {x : ι → β} {x₀ : β} (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun i ↦ F i (x i)) l (𝓝 (F₀ x₀)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have h1 : ∀ᶠ i in l, dist (F₀ (x i)) (F i (x i)) < δ / 2 :=
    ((Metric.tendstoUniformly_iff.mp hunif) (δ / 2) (half_pos hδ)).mono fun i hi ↦ hi (x i)
  have h2 : ∀ᶠ i in l, dist (F₀ (x i)) (F₀ x₀) < δ / 2 :=
    Metric.tendsto_nhds.mp (hcont.continuousAt.tendsto.comp hx) (δ / 2) (half_pos hδ)
  filter_upwards [h1, h2] with i hi1 hi2
  calc dist (F i (x i)) (F₀ x₀)
      ≤ dist (F i (x i)) (F₀ (x i)) + dist (F₀ (x i)) (F₀ x₀) := dist_triangle _ _ _
    _ = dist (F₀ (x i)) (F i (x i)) + dist (F₀ (x i)) (F₀ x₀) := by rw [dist_comm]
    _ < δ / 2 + δ / 2 := add_lt_add hi1 hi2
    _ = δ := add_halves δ

private theorem tendsto_map12_of_tendsto {ι : Type*} {l : Filter ι}
    {G : ι → ℝ × ℝ → ℝ × ℝ} {G₀ : ℝ × ℝ → ℝ × ℝ}
    (hunif : TendstoUniformly G G₀ l) (hcont : Continuous G₀)
    {t : ι → ℝ × ℝ × ℝ} {t₀ : ℝ × ℝ × ℝ} (ht : Tendsto t l (𝓝 t₀)) :
    Tendsto (fun i ↦ YangBaxter.map12 (G i) (t i)) l (𝓝 (YangBaxter.map12 G₀ t₀)) := by
  have ht1 : Tendsto (fun i ↦ (t i).1) l (𝓝 t₀.1) := (continuous_fst.tendsto t₀).comp ht
  have ht2 : Tendsto (fun i ↦ (t i).2) l (𝓝 t₀.2) := (continuous_snd.tendsto t₀).comp ht
  have ht21 : Tendsto (fun i ↦ (t i).2.1) l (𝓝 t₀.2.1) := (continuous_fst.tendsto t₀.2).comp ht2
  have ht22 : Tendsto (fun i ↦ (t i).2.2) l (𝓝 t₀.2.2) := (continuous_snd.tendsto t₀.2).comp ht2
  have hG := tendsto_apply_of_tendstoUniformly hunif hcont (ht1.prodMk_nhds ht21)
  exact ((continuous_fst.tendsto _).comp hG).prodMk_nhds
    (((continuous_snd.tendsto _).comp hG).prodMk_nhds ht22)

private theorem tendsto_map13_of_tendsto {ι : Type*} {l : Filter ι}
    {G : ι → ℝ × ℝ → ℝ × ℝ} {G₀ : ℝ × ℝ → ℝ × ℝ}
    (hunif : TendstoUniformly G G₀ l) (hcont : Continuous G₀)
    {t : ι → ℝ × ℝ × ℝ} {t₀ : ℝ × ℝ × ℝ} (ht : Tendsto t l (𝓝 t₀)) :
    Tendsto (fun i ↦ YangBaxter.map13 (G i) (t i)) l (𝓝 (YangBaxter.map13 G₀ t₀)) := by
  have ht1 : Tendsto (fun i ↦ (t i).1) l (𝓝 t₀.1) := (continuous_fst.tendsto t₀).comp ht
  have ht2 : Tendsto (fun i ↦ (t i).2) l (𝓝 t₀.2) := (continuous_snd.tendsto t₀).comp ht
  have ht21 : Tendsto (fun i ↦ (t i).2.1) l (𝓝 t₀.2.1) := (continuous_fst.tendsto t₀.2).comp ht2
  have ht22 : Tendsto (fun i ↦ (t i).2.2) l (𝓝 t₀.2.2) := (continuous_snd.tendsto t₀.2).comp ht2
  have hG := tendsto_apply_of_tendstoUniformly hunif hcont (ht1.prodMk_nhds ht22)
  exact ((continuous_fst.tendsto _).comp hG).prodMk_nhds
    (ht21.prodMk_nhds ((continuous_snd.tendsto _).comp hG))

private theorem tendsto_map23_of_tendsto {ι : Type*} {l : Filter ι}
    {G : ι → ℝ × ℝ → ℝ × ℝ} {G₀ : ℝ × ℝ → ℝ × ℝ}
    (hunif : TendstoUniformly G G₀ l) (hcont : Continuous G₀)
    {t : ι → ℝ × ℝ × ℝ} {t₀ : ℝ × ℝ × ℝ} (ht : Tendsto t l (𝓝 t₀)) :
    Tendsto (fun i ↦ YangBaxter.map23 (G i) (t i)) l (𝓝 (YangBaxter.map23 G₀ t₀)) := by
  have ht1 : Tendsto (fun i ↦ (t i).1) l (𝓝 t₀.1) := (continuous_fst.tendsto t₀).comp ht
  have ht2 : Tendsto (fun i ↦ (t i).2) l (𝓝 t₀.2) := (continuous_snd.tendsto t₀).comp ht
  have ht21 : Tendsto (fun i ↦ (t i).2.1) l (𝓝 t₀.2.1) := (continuous_fst.tendsto t₀.2).comp ht2
  have ht22 : Tendsto (fun i ↦ (t i).2.2) l (𝓝 t₀.2.2) := (continuous_snd.tendsto t₀.2).comp ht2
  have hG := tendsto_apply_of_tendstoUniformly hunif hcont (ht21.prodMk_nhds ht22)
  exact ht1.prodMk_nhds hG

private theorem conj_evalPair2_eq (f : PosRatFunc 2 × PosRatFunc 2) {ε : ℝ} (hε : ε ≠ 0) :
    (fun p : ℝ × ℝ ↦
        let q := evalPair2 f
          (⟨tropScale ε p.1, tropScale_pos ε p.1⟩, ⟨tropScale ε p.2, tropScale_pos ε p.2⟩)
        (tropUnscale ε q.1.1, tropUnscale ε q.2.1)) =
      Prod.map (tropScaleHomeomorph hε).toEquiv.symm (tropScaleHomeomorph hε).toEquiv.symm ∘
        evalPair2 f ∘
        Prod.map (tropScaleHomeomorph hε).toEquiv (tropScaleHomeomorph hε).toEquiv := by
  ext ⟨u, v⟩
  · have hu : tropScaleHomeomorph hε u = ⟨tropScale ε u, tropScale_pos ε u⟩ :=
      Subtype.ext (tropScaleHomeomorph_apply_coe hε u)
    have hv : tropScaleHomeomorph hε v = ⟨tropScale ε v, tropScale_pos ε v⟩ :=
      Subtype.ext (tropScaleHomeomorph_apply_coe hε v)
    simp [Function.comp_apply, hu, hv]
  · have hu : tropScaleHomeomorph hε u = ⟨tropScale ε u, tropScale_pos ε u⟩ :=
      Subtype.ext (tropScaleHomeomorph_apply_coe hε u)
    have hv : tropScaleHomeomorph hε v = ⟨tropScale ε v, tropScale_pos ε v⟩ :=
      Subtype.ext (tropScaleHomeomorph_apply_coe hε v)
    simp [Function.comp_apply, hu, hv]

private theorem conj_evalParamPair_eq (f : PosRatFunc 4 × PosRatFunc 4) (a b : ℝ) {ε : ℝ}
    (hε : ε ≠ 0) :
    (fun p : ℝ × ℝ ↦
        let q := evalParamPair f ⟨tropScale ε a, tropScale_pos ε a⟩
          ⟨tropScale ε b, tropScale_pos ε b⟩
          (⟨tropScale ε p.1, tropScale_pos ε p.1⟩, ⟨tropScale ε p.2, tropScale_pos ε p.2⟩)
        (tropUnscale ε q.1.1, tropUnscale ε q.2.1)) =
      Prod.map (tropScaleHomeomorph hε).toEquiv.symm (tropScaleHomeomorph hε).toEquiv.symm ∘
        evalParamPair f ((tropScaleHomeomorph hε).toEquiv a)
          ((tropScaleHomeomorph hε).toEquiv b) ∘
        Prod.map (tropScaleHomeomorph hε).toEquiv (tropScaleHomeomorph hε).toEquiv := by
  have ha : (tropScaleHomeomorph hε).toEquiv a = ⟨tropScale ε a, tropScale_pos ε a⟩ :=
    Subtype.ext (tropScaleHomeomorph_apply_coe hε a)
  have hb : (tropScaleHomeomorph hε).toEquiv b = ⟨tropScale ε b, tropScale_pos ε b⟩ :=
    Subtype.ext (tropScaleHomeomorph_apply_coe hε b)
  ext ⟨u, v⟩
  · have hu : tropScaleHomeomorph hε u = ⟨tropScale ε u, tropScale_pos ε u⟩ :=
      Subtype.ext (tropScaleHomeomorph_apply_coe hε u)
    have hv : tropScaleHomeomorph hε v = ⟨tropScale ε v, tropScale_pos ε v⟩ :=
      Subtype.ext (tropScaleHomeomorph_apply_coe hε v)
    simp [Function.comp_apply, ha, hb, hu, hv]
  · have hu : tropScaleHomeomorph hε u = ⟨tropScale ε u, tropScale_pos ε u⟩ :=
      Subtype.ext (tropScaleHomeomorph_apply_coe hε u)
    have hv : tropScaleHomeomorph hε v = ⟨tropScale ε v, tropScale_pos ε v⟩ :=
      Subtype.ext (tropScaleHomeomorph_apply_coe hε v)
    simp [Function.comp_apply, ha, hb, hu, hv]

/-- If `f = (f₁, f₂)` in `ℝ₊(x, y)²` induces a set-theoretic solution `evalPair2 f` of the
Yang--Baxter equation on `ℝ₊²`, then its min-plus ultra-discretization `tropPair2 f` satisfies the
Yang--Baxter equation on `ℝ²`. -/
theorem isQYBESolution_tropPair2_of_evalPair2 {f : PosRatFunc 2 × PosRatFunc 2}
    (hF : YangBaxter.IsQYBESolution (evalPair2 f)) :
    YangBaxter.IsQYBESolution (tropPair2 f) := by
  have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  let Fε : ℝ → ℝ × ℝ → ℝ × ℝ := fun ε p ↦
    let q := evalPair2 f
      (⟨tropScale ε p.1, tropScale_pos ε p.1⟩, ⟨tropScale ε p.2, tropScale_pos ε p.2⟩)
    (tropUnscale ε q.1.1, tropUnscale ε q.2.1)
  have hunif : TendstoUniformly Fε (tropPair2 f) (𝓝[>] (0 : ℝ)) := tendstoUniformly_tropPair2 f
  have hcont : Continuous (tropPair2 f) := continuous_tropPair2 f
  rw [YangBaxter.isQYBESolution_iff_forall]
  intro x y z
  have hlhs := tendsto_map12_of_tendsto hunif hcont
    (tendsto_map13_of_tendsto hunif hcont
      (tendsto_map23_of_tendsto hunif hcont (tendsto_const_nhds (x := (x, y, z)))))
  have hrhs := tendsto_map23_of_tendsto hunif hcont
    (tendsto_map13_of_tendsto hunif hcont
      (tendsto_map12_of_tendsto hunif hcont (tendsto_const_nhds (x := (x, y, z)))))
  have hev : (fun ε ↦ YangBaxter.map12 (Fε ε) (YangBaxter.map13 (Fε ε)
        (YangBaxter.map23 (Fε ε) (x, y, z)))) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε ↦ YangBaxter.map23 (Fε ε) (YangBaxter.map13 (Fε ε)
        (YangBaxter.map12 (Fε ε) (x, y, z)))) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hconj : Fε ε =
        Prod.map (tropScaleHomeomorph hε.ne').toEquiv.symm
          (tropScaleHomeomorph hε.ne').toEquiv.symm ∘
          evalPair2 f ∘
          Prod.map (tropScaleHomeomorph hε.ne').toEquiv
            (tropScaleHomeomorph hε.ne').toEquiv :=
      conj_evalPair2_eq f hε.ne'
    rw [hconj]
    exact YangBaxter.isQYBESolution_iff_forall _ |>.mp
      (isQYBESolution_conj_equiv hF (tropScaleHomeomorph hε.ne').toEquiv) x y z
  exact tendsto_nhds_unique (hlhs.congr' hev) hrhs

/-- If `evalPair2 f` is unitary (`F_{21} ∘ F = id`) on `ℝ₊²`, then its min-plus
ultra-discretization `tropPair2 f` is unitary on `ℝ²`. -/
theorem isUnitary_tropPair2_of_evalPair2 {f : PosRatFunc 2 × PosRatFunc 2}
    (hU : YangBaxter.IsUnitary (evalPair2 f)) :
    YangBaxter.IsUnitary (tropPair2 f) := by
  have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  let Fε : ℝ → ℝ × ℝ → ℝ × ℝ := fun ε p ↦
    let q := evalPair2 f
      (⟨tropScale ε p.1, tropScale_pos ε p.1⟩, ⟨tropScale ε p.2, tropScale_pos ε p.2⟩)
    (tropUnscale ε q.1.1, tropUnscale ε q.2.1)
  have hunif : TendstoUniformly Fε (tropPair2 f) (𝓝[>] (0 : ℝ)) := tendstoUniformly_tropPair2 f
  have hcont : Continuous (tropPair2 f) := continuous_tropPair2 f
  rw [YangBaxter.isUnitary_iff_forall]
  intro x y
  have hinner : Tendsto (fun ε ↦ Prod.swap (Fε ε (x, y))) (𝓝[>] (0 : ℝ))
      (𝓝 (Prod.swap (tropPair2 f (x, y)))) :=
    (continuous_swap.tendsto _).comp (hunif.tendsto_at (x, y))
  have hlhs : Tendsto (fun ε ↦ Prod.swap (Fε ε (Prod.swap (Fε ε (x, y))))) (𝓝[>] (0 : ℝ))
      (𝓝 (Prod.swap (tropPair2 f (Prod.swap (tropPair2 f (x, y)))))) :=
    (continuous_swap.tendsto _).comp
      (tendsto_apply_of_tendstoUniformly hunif hcont hinner)
  have hev : (fun ε ↦ Prod.swap (Fε ε (Prod.swap (Fε ε (x, y))))) =ᶠ[𝓝[>] (0 : ℝ)]
      fun _ ↦ (x, y) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hconj : Fε ε =
        Prod.map (tropScaleHomeomorph hε.ne').toEquiv.symm
          (tropScaleHomeomorph hε.ne').toEquiv.symm ∘
          evalPair2 f ∘
          Prod.map (tropScaleHomeomorph hε.ne').toEquiv
            (tropScaleHomeomorph hε.ne').toEquiv :=
      conj_evalPair2_eq f hε.ne'
    rw [hconj]
    exact YangBaxter.isUnitary_iff_forall _ |>.mp
      (isUnitary_conj_equiv hU (tropScaleHomeomorph hε.ne').toEquiv) x y
  exact tendsto_nhds_unique (hlhs.congr' hev) tendsto_const_nhds

/-- Preservation of the parametrized Yang--Baxter property under ultra-discretization: if
`evalParamPair f` satisfies `IsParamYangBaxter` on `PosReal × PosReal` with parameters in
`PosReal`, then `tropParamPair f` satisfies `IsParamYangBaxter` on `ℝ × ℝ` with parameters in
`ℝ`. -/
theorem isParamYangBaxter_tropParamPair {f : PosRatFunc 4 × PosRatFunc 4}
    (hYB : IsParamYangBaxter (evalParamPair f)) :
    IsParamYangBaxter (tropParamPair f) := by
  have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  rw [isParamYangBaxter_iff]
  intro α β γ
  funext ⟨x, y, z⟩
  let Fε : ℝ → ℝ → ℝ → ℝ × ℝ → ℝ × ℝ := fun a b ε p ↦
    let q := evalParamPair f ⟨tropScale ε a, tropScale_pos ε a⟩
      ⟨tropScale ε b, tropScale_pos ε b⟩
      (⟨tropScale ε p.1, tropScale_pos ε p.1⟩, ⟨tropScale ε p.2, tropScale_pos ε p.2⟩)
    (tropUnscale ε q.1.1, tropUnscale ε q.2.1)
  have hlhs := tendsto_map12_of_tendsto (tendstoUniformly_tropParamPair f α β)
    (continuous_tropParamPair f α β)
    (tendsto_map13_of_tendsto (tendstoUniformly_tropParamPair f α γ)
      (continuous_tropParamPair f α γ)
      (tendsto_map23_of_tendsto (tendstoUniformly_tropParamPair f β γ)
        (continuous_tropParamPair f β γ) (tendsto_const_nhds (x := (x, y, z)))))
  have hrhs := tendsto_map23_of_tendsto (tendstoUniformly_tropParamPair f β γ)
    (continuous_tropParamPair f β γ)
    (tendsto_map13_of_tendsto (tendstoUniformly_tropParamPair f α γ)
      (continuous_tropParamPair f α γ)
      (tendsto_map12_of_tendsto (tendstoUniformly_tropParamPair f α β)
        (continuous_tropParamPair f α β) (tendsto_const_nhds (x := (x, y, z)))))
  have hev : (fun ε ↦ YangBaxter.map12 (Fε α β ε) (YangBaxter.map13 (Fε α γ ε)
        (YangBaxter.map23 (Fε β γ ε) (x, y, z)))) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε ↦ YangBaxter.map23 (Fε β γ ε) (YangBaxter.map13 (Fε α γ ε)
        (YangBaxter.map12 (Fε α β ε) (x, y, z)))) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    let e : ℝ ≃ PosReal := (tropScaleHomeomorph hε.ne').toEquiv
    have hxyz : (x, y, z) = (e.symm (e x), e.symm (e y), e.symm (e z)) := by simp
    have heq := congr_fun (isParamYangBaxter_iff _ |>.mp hYB (e α) (e β) (e γ))
      (e x, e y, e z)
    simp only [Function.comp_apply] at heq
    have hc12 : Fε α β ε = Prod.map e.symm e.symm ∘ evalParamPair f (e α) (e β) ∘ Prod.map e e :=
      conj_evalParamPair_eq f α β hε.ne'
    have hc13 : Fε α γ ε = Prod.map e.symm e.symm ∘ evalParamPair f (e α) (e γ) ∘ Prod.map e e :=
      conj_evalParamPair_eq f α γ hε.ne'
    have hc23 : Fε β γ ε = Prod.map e.symm e.symm ∘ evalParamPair f (e β) (e γ) ∘ Prod.map e e :=
      conj_evalParamPair_eq f β γ hε.ne'
    rw [hc12, hc13, hc23]
    conv_lhs => rw [hxyz, map23_conj_apply, map13_conj_apply, map12_conj_apply]
    conv_rhs => rw [hxyz, map12_conj_apply, map13_conj_apply, map23_conj_apply]
    rw [heq]
  exact tendsto_nhds_unique (hlhs.congr' hev) hrhs

/-- Preservation of parametrized reversibility (`F_{21}^{β,α} ∘ F_{12}^{α,β} = id`) under
ultra-discretization. -/
theorem isReversibleParam_tropParamPair {f : PosRatFunc 4 × PosRatFunc 4}
    (hRev : IsReversibleParam (evalParamPair f)) :
    IsReversibleParam (tropParamPair f) := by
  have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  rw [isReversibleParam_iff]
  intro α β
  funext ⟨x, y⟩
  let Fε : ℝ → ℝ → ℝ → ℝ × ℝ → ℝ × ℝ := fun a b ε p ↦
    let q := evalParamPair f ⟨tropScale ε a, tropScale_pos ε a⟩
      ⟨tropScale ε b, tropScale_pos ε b⟩
      (⟨tropScale ε p.1, tropScale_pos ε p.1⟩, ⟨tropScale ε p.2, tropScale_pos ε p.2⟩)
    (tropUnscale ε q.1.1, tropUnscale ε q.2.1)
  have hinner : Tendsto (fun ε ↦ Prod.swap (Fε α β ε (x, y))) (𝓝[>] (0 : ℝ))
      (𝓝 (Prod.swap (tropParamPair f α β (x, y)))) :=
    (continuous_swap.tendsto _).comp
      ((tendstoUniformly_tropParamPair f α β).tendsto_at (x, y))
  have hlhs : Tendsto (fun ε ↦ Prod.swap (Fε β α ε (Prod.swap (Fε α β ε (x, y)))))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Prod.swap (tropParamPair f β α (Prod.swap (tropParamPair f α β (x, y)))))) :=
    (continuous_swap.tendsto _).comp
      (tendsto_apply_of_tendstoUniformly (tendstoUniformly_tropParamPair f β α)
        (continuous_tropParamPair f β α) hinner)
  have hev : (fun ε ↦ Prod.swap (Fε β α ε (Prod.swap (Fε α β ε (x, y))))) =ᶠ[𝓝[>] (0 : ℝ)]
      fun _ ↦ (x, y) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    let e : ℝ ≃ PosReal := (tropScaleHomeomorph hε.ne').toEquiv
    have heq := congr_fun (isReversibleParam_iff _ |>.mp hRev (e α) (e β)) (e x, e y)
    simp only [Function.comp_apply, id_eq] at heq
    have hc1 : Fε α β ε = Prod.map e.symm e.symm ∘ evalParamPair f (e α) (e β) ∘ Prod.map e e :=
      conj_evalParamPair_eq f α β hε.ne'
    have hc2 : Fε β α ε = Prod.map e.symm e.symm ∘ evalParamPair f (e β) (e α) ∘ Prod.map e e :=
      conj_evalParamPair_eq f β α hε.ne'
    rw [hc1, hc2, swap_conj_swap_conj_apply, heq]
    simp
  exact tendsto_nhds_unique (hlhs.congr' hev) tendsto_const_nhds

/-- If `evalParamPair f` is a reversible Yang--Baxter family on `PosReal × PosReal` with
parameters in `PosReal`, then `tropParamPair f` is a reversible Yang--Baxter family on `ℝ × ℝ`
with parameters in `ℝ`. -/
theorem isReversibleYangBaxter_tropParamPair {f : PosRatFunc 4 × PosRatFunc 4}
    (h : IsReversibleYangBaxter (evalParamPair f)) :
    IsReversibleYangBaxter (tropParamPair f) := by
  rw [isReversibleYangBaxter_iff] at h ⊢
  exact ⟨isParamYangBaxter_tropParamPair h.1, isReversibleParam_tropParamPair h.2⟩

/-! ### 5. Loss of parameter dependence under fixed-parameter tropicalization -/

/-- Multiplying any `f : PosRatFunc n` by positive constants `α, β > 0` inside `ℝ₊(x₁, …, xₙ)`
before tropicalizing yields identical tropicalizations, whereas treating the parameter as a
variable retains linear dependence on the parameter. -/
theorem trop_const_mul_eq_trop {n : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (f : PosRatFunc n) :
    (PosRatFunc.const hα * f).trop = (PosRatFunc.const hβ * f).trop := by
  ext x
  simp

/-- Two-variable specialization of `H_III^{B,α,β}` obtained by fixing positive real parameters
`α, β > 0` as constants inside `PosRatFunc 2 × PosRatFunc 2` prior to tropicalization. -/
def hIIIBFixedRat {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : PosRatFunc 2 × PosRatFunc 2 :=
  (PosRatFunc.X 1 *
      ((1 + PosRatFunc.const hβ * PosRatFunc.X 0 * PosRatFunc.X 1) /
        (1 + PosRatFunc.const hα * PosRatFunc.X 0 * PosRatFunc.X 1)),
   PosRatFunc.X 0 *
      ((1 + PosRatFunc.const hα * PosRatFunc.X 0 * PosRatFunc.X 1) /
        (1 + PosRatFunc.const hβ * PosRatFunc.X 0 * PosRatFunc.X 1)))

theorem hIIIBFixedRat_def {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    hIIIBFixedRat hα hβ =
      (PosRatFunc.X 1 *
          ((1 + PosRatFunc.const hβ * PosRatFunc.X 0 * PosRatFunc.X 1) /
            (1 + PosRatFunc.const hα * PosRatFunc.X 0 * PosRatFunc.X 1)),
       PosRatFunc.X 0 *
          ((1 + PosRatFunc.const hα * PosRatFunc.X 0 * PosRatFunc.X 1) /
            (1 + PosRatFunc.const hβ * PosRatFunc.X 0 * PosRatFunc.X 1))) := by rfl

/-- On `PosReal × PosReal`, `hIIIBFixedRat hα hβ` evaluates to the exact positive-orthant member
`hIIIBMap ⟨α, hα⟩ ⟨β, hβ⟩`. -/
theorem evalPair2_hIIIBFixedRat {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    evalPair2 (hIIIBFixedRat hα hβ) = hIIIBMap ⟨α, hα⟩ ⟨β, hβ⟩ := by
  ext ⟨x, y⟩ : 1
  have hx2 : ∀ i : Fin 2, 0 < (PosRatFunc.vec2 x y i).1 := fun i ↦ (PosRatFunc.vec2 x y i).2
  have hx4 : ∀ i : Fin 4, 0 < (PosRatFunc.vec4 x y ⟨α, hα⟩ ⟨β, hβ⟩ i).1 :=
    fun i ↦ (PosRatFunc.vec4 x y ⟨α, hα⟩ ⟨β, hβ⟩ i).2
  ext <;> simp [hIIIBFixedRat_def, hIIIBMap_def, hIIIBRat_def, hx2, hx4]

/-- Tropicalizing `H_III^{B,α,β}` after fixing `α, β > 0` as constants in `ℝ₊(x, y)` erases all
dependence on `(α, β)` and collapses to the coordinate swap `(x, y) ↦ (y, x)`. -/
theorem tropPair2_hIIIBFixedRat {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    tropPair2 (hIIIBFixedRat hα hβ) = Prod.swap := by
  ext ⟨x, y⟩ <;> simp [hIIIBFixedRat_def]

/-- By contrast, ultra-discretizing `H_III^B` in `ℝ₊(x, y, α, β)²` via `hIIIBTrop` retains genuine
parameter dependence: whenever `α ≠ β`, `hIIIBTrop α β` does not collapse to `Prod.swap`. -/
theorem hIIIBTrop_ne_swap {α β : ℝ} (hαβ : α ≠ β) : hIIIBTrop α β ≠ Prod.swap := by
  intro heq
  let x : ℝ := min (-α) (-β)
  have hxα : α + x ≤ 0 := by
    have hle : x ≤ -α := min_le_left _ _
    linarith
  have hxβ : β + x ≤ 0 := by
    have hle : x ≤ -β := min_le_right _ _
    linarith
  have hpt := congrArg Prod.fst (congr_fun heq (x, 0))
  simp only [hIIIBTrop_def, tropParamPair_apply, hIIIBRat_def, PosRatFunc.trop_mul,
    PosRatFunc.trop_div, PosRatFunc.trop_add, PosRatFunc.trop_one, PosRatFunc.trop_X,
    PosRatFunc.vec4_zero, PosRatFunc.vec4_one, PosRatFunc.vec4_two, PosRatFunc.vec4_three,
    add_zero, zero_add, Prod.fst_swap] at hpt
  rw [min_eq_right hxβ, min_eq_right hxα] at hpt
  exact hαβ (by linarith)

end Papers.arxiv_2504_21359
