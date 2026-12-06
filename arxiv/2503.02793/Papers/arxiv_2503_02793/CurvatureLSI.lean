module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Salez, Pierre Youssef, "Intrinsic
   regularity in the discrete log-Sobolev inequality", arXiv:2503.02793v1,
   https://arxiv.org/abs/2503.02793v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02793.HerbstAndExtremizers
public import Papers.arxiv_2503_02793.SemigroupRegularity

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Intrinsic Regularity, LSI/MLSI Equivalence, Curvature Bounds, and Reversibilization

Main theorems and corollaries of Justin Salez and Pierre Youssef, *Intrinsic regularity in the
discrete log-Sobolev inequality* (`arXiv:2503.02793`), proved under standard Lean axioms:

1. **Two-state swap rigidity**: every positive log-Sobolev extremizer of a two-state
   zero-diagonal swap chain is constant (`const_of_lsi_extremizer_of_isTwoStateSwap`).
2. **Intrinsic regularity of log-Sobolev extremizers (Theorem 1)**: every positive function $f$
   achieving equality in the discrete log-Sobolev inequality satisfies
   $\mathrm{Lip}_T(\log f) \le 14 \log d$ (`lipConst_log_le_of_lsi_extremizer`).
3. **Quantitative equivalence between LSI and MLSI (Theorem 2)**:
   $4\mathrm{t}_{\mathrm{MLS}}(T, \pi) \le \mathrm{t}_{\mathrm{LS}}(T, \pi) \le
   15\mathrm{t}_{\mathrm{MLS}}(T, \pi)\log d$ whenever $d \ge 2$
   (`invLogSobolevConst_bounds`, plus `invLogSobolevConst_bounds_of_three_le_card` and the
   unconditional `max d 2` form `invLogSobolevConst_bounds_max_two`).
4. **Bakry–Émery curvature and LSI (Theorem 3) & sparse chains (Remark 1)**: whenever the
   Bakry–Émery curvature $\kappa$ is positive and $d \ge 2$,
   $\mathrm{t}_{\mathrm{LS}}(T, \pi) \le \frac{33 \log d}{\kappa}$
   (`invLogSobolevConst_le_of_hasBakryEmeryCurvature`,
   `invLogSobolevConst_le_of_bakryEmeryCurvature`,
   `invLogSobolevConst_le_of_bakryEmeryCurvature_max_two`,
   `invLogSobolevConst_le_of_hasBakryEmeryCurvature_max_two`), together with the bounded-sparsity
   corollaries (`invLogSobolevConst_le_of_sparsityParam_le`,
   `invLogSobolevConst_le_of_hasBakryEmeryCurvature_of_sparsityParam_le`,
   `invLogSobolevConst_le_of_sparsityParam_le_of_two_le`,
   `invLogSobolevConst_le_of_hasBakryEmeryCurvature_of_two_le`).
5. **Additive reversibilization for non-reversible chains (Remark 3)**: construction and
   irreducibility/reversibility of
   $\widehat{T}(x, y) = \frac{\pi(x)T(x,y) + \pi(y)T(y,x)}{2\pi(x)}$,
   invariance $\mathrm{t}_{\mathrm{LS}}(\widehat{T}, \pi) = \mathrm{t}_{\mathrm{LS}}(T, \pi)$,
   comparison $\mathrm{t}_{\mathrm{MLS}}(\widehat{T}, \pi) \le 2\mathrm{t}_{\mathrm{MLS}}(T, \pi)$,
   and the non-reversible bound
   $\mathrm{t}_{\mathrm{LS}}(T, \pi) \le 30\mathrm{t}_{\mathrm{MLS}}(T, \pi)\log \widehat{d}$.
6. **Ollivier–Ricci curvature conjecture (Conjecture 1) and Peres–Tetali implication**: formal
   statement `OllivierRicciLogSobolevConjecture` and deduction
   $\mathrm{t}_{\mathrm{LS}}(T, \pi) \le \frac{15 c_0 \log d}{\tilde{\kappa}}$ from any
   Peres–Tetali bound $\mathrm{t}_{\mathrm{MLS}}(T, \pi) \le \frac{c_0}{\tilde{\kappa}}$.

## Main declarations

* `Papers.arxiv_2503_02793.const_of_lsi_extremizer_of_isTwoStateSwap`.
* `Papers.arxiv_2503_02793.lipConst_log_le_of_lsi_extremizer` (Theorem 1).
* `Papers.arxiv_2503_02793.invLogSobolevConst_bounds`,
  `Papers.arxiv_2503_02793.invLogSobolevConst_bounds_of_three_le_card`,
  `Papers.arxiv_2503_02793.invLogSobolevConst_bounds_max_two` (Theorem 2).
* `Papers.arxiv_2503_02793.invLogSobolevConst_le_of_hasBakryEmeryCurvature`,
  `Papers.arxiv_2503_02793.invLogSobolevConst_le_of_bakryEmeryCurvature`,
  `Papers.arxiv_2503_02793.invLogSobolevConst_le_of_bakryEmeryCurvature_max_two`,
  `Papers.arxiv_2503_02793.invLogSobolevConst_le_of_hasBakryEmeryCurvature_max_two` (Theorem 3).
* `Papers.arxiv_2503_02793.invLogSobolevConst_le_of_sparsityParam_le`,
  `Papers.arxiv_2503_02793.invLogSobolevConst_le_of_hasBakryEmeryCurvature_of_sparsityParam_le`,
  `Papers.arxiv_2503_02793.invLogSobolevConst_le_of_sparsityParam_le_of_two_le`,
  `Papers.arxiv_2503_02793.invLogSobolevConst_le_of_hasBakryEmeryCurvature_of_two_le`
  (Remark 1).
* `Papers.arxiv_2503_02793.additiveReversibilization`,
  `Papers.arxiv_2503_02793.invLogSobolevConst_additiveReversibilization`,
  `Papers.arxiv_2503_02793.genDirichletForm_le_two_mul_additiveReversibilization_log`,
  `Papers.arxiv_2503_02793.invModLogSobolevConst_additiveReversibilization_le`,
  `Papers.arxiv_2503_02793.invLogSobolevConst_le_thirty_mul_of_nonreversible`,
  `Papers.arxiv_2503_02793.invLogSobolevConst_le_thirty_mul_of_nonreversible_max_two` (Remark 3).
* `Papers.arxiv_2503_02793.OllivierRicciLogSobolevConjecture`,
  `Papers.arxiv_2503_02793.invLogSobolevConst_le_of_peresTetaliBound` (Conjecture 1).

## Source correspondence

* `main.tex`, Section 1 (lines 110–169): Theorem 1, Theorem 2, Theorem 3,
  Remark 1 (Sparse chains), Remark 3 (Reversibility),
  Conjecture 1, and the Peres–Tetali implication.
* `main.tex`, Section 2.1 (lines 215–244), Section 2.2
  (lines 246–261), and Section 2.3 (lines 319–344): proofs of Theorems 1, 2, and 3.
-/

public section

open scoped BigOperators Matrix NNReal Topology
open Filter Finset ProbabilityTheory

namespace Papers.arxiv_2503_02793

/-! ### 1. Two-state swap rigidity and Theorem 1 -/

section TheoremOneAndTwo

variable {X : Type*} [Fintype X]

private lemma hasDerivAt_sqrt' {t : ℝ} (ht : 0 < t) :
    HasDerivAt Real.sqrt (2 * Real.sqrt t)⁻¹ t := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hcont : Tendsto (fun s : ℝ ↦ (Real.sqrt s + Real.sqrt t)⁻¹) (𝓝[≠] t)
      (𝓝 (2 * Real.sqrt t)⁻¹) := by
    have h1 : Tendsto (fun s : ℝ ↦ Real.sqrt s + Real.sqrt t) (𝓝[≠] t)
        (𝓝 (Real.sqrt t + Real.sqrt t)) :=
      ((Real.continuous_sqrt.tendsto t).mono_left nhdsWithin_le_nhds).add tendsto_const_nhds
    have hne : Real.sqrt t + Real.sqrt t ≠ 0 := by positivity
    simpa [two_mul] using h1.inv₀ hne
  refine hcont.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht), self_mem_nhdsWithin] with s (hs : 0 < s)
    (hne : s ≠ t)
  have hden1 : Real.sqrt s + Real.sqrt t ≠ 0 := by positivity
  rw [slope_def_field, inv_eq_one_div, div_eq_div_iff hden1 (sub_ne_zero.mpr hne)]
  have hsq : (Real.sqrt s - Real.sqrt t) * (Real.sqrt s + Real.sqrt t) = s - t := by
    nlinarith [Real.mul_self_sqrt hs.le, Real.mul_self_sqrt ht.le]
  linarith

private lemma sqrt_mul_log_add_symm_eq_zero_iff {u : ℝ} (hu0 : 0 < u) (hu2 : u < 2) :
    Real.sqrt u * Real.log u + Real.sqrt (2 - u) * Real.log (2 - u) = 0 ↔ u = 1 := by
  refine ⟨fun heq ↦ ?_, fun hu1 ↦ by subst hu1; norm_num⟩
  let ψ : ℝ → ℝ := fun t ↦ Real.sqrt t * Real.log t + Real.sqrt (2 - t) * Real.log (2 - t)
  let ψ' : ℝ → ℝ := fun t ↦
    (Real.log t + 2) / (2 * Real.sqrt t) - (Real.log (2 - t) + 2) / (2 * Real.sqrt (2 - t))
  let ψ'' : ℝ → ℝ := fun t ↦
    -Real.log t / (4 * t * Real.sqrt t) - Real.log (2 - t) / (4 * (2 - t) * Real.sqrt (2 - t))
  have hterm_deriv (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun s : ℝ ↦ Real.sqrt s * Real.log s)
        ((Real.log t + 2) / (2 * Real.sqrt t)) t := by
    refine ((hasDerivAt_sqrt' ht).mul (Real.hasDerivAt_log ht.ne')).congr_deriv ?_
    have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have hsq2 : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
    calc (2 * Real.sqrt t)⁻¹ * Real.log t + Real.sqrt t * t⁻¹
        = (2 * Real.sqrt t)⁻¹ * Real.log t + Real.sqrt t * (Real.sqrt t * Real.sqrt t)⁻¹ := by
          rw [hsq2]
      _ = (Real.log t + 2) / (2 * Real.sqrt t) := by field_simp [hst]
  have hterm_deriv2 (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun s : ℝ ↦ (Real.log s + 2) / (2 * Real.sqrt s))
        (-Real.log t / (4 * t * Real.sqrt t)) t := by
    have hnum : HasDerivAt (fun s : ℝ ↦ Real.log s + 2) t⁻¹ t :=
      (Real.hasDerivAt_log ht.ne').add_const 2
    have hden : HasDerivAt (fun s : ℝ ↦ 2 * Real.sqrt s) (2 * (2 * Real.sqrt t)⁻¹) t :=
      (hasDerivAt_sqrt' ht).const_mul 2
    refine (hnum.div hden (by positivity)).congr_deriv ?_
    have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have hsq2 : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
    calc (t⁻¹ * (2 * Real.sqrt t) - (Real.log t + 2) * (2 * (2 * Real.sqrt t)⁻¹)) /
            (2 * Real.sqrt t) ^ 2
        = ((Real.sqrt t * Real.sqrt t)⁻¹ * (2 * Real.sqrt t) -
            (Real.log t + 2) * (2 * (2 * Real.sqrt t)⁻¹)) / (2 * Real.sqrt t) ^ 2 := by
          rw [hsq2]
      _ = -Real.log t / (4 * (Real.sqrt t * Real.sqrt t) * Real.sqrt t) := by
          field_simp [hst]; ring
      _ = -Real.log t / (4 * t * Real.sqrt t) := by rw [hsq2]
  have hderiv1 : ∀ t ∈ Set.Ioo (0 : ℝ) 2, HasDerivAt ψ (ψ' t) t := fun t ht ↦ by
    have h1 := hterm_deriv t ht.1
    have hsub : HasDerivAt (fun s : ℝ ↦ 2 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 2
    have h2 := (hterm_deriv (2 - t) (by linarith [ht.2])).comp t hsub
    refine (h1.add h2).congr_deriv ?_
    dsimp only [ψ', Function.comp_def]; ring
  have hderiv2 : ∀ t ∈ Set.Ioo (0 : ℝ) 2, HasDerivAt ψ' (ψ'' t) t := fun t ht ↦ by
    have h1 := hterm_deriv2 t ht.1
    have hsub : HasDerivAt (fun s : ℝ ↦ 2 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 2
    have h2 := (hterm_deriv2 (2 - t) (by linarith [ht.2])).comp t hsub
    refine (h1.sub h2).congr_deriv ?_
    dsimp only [ψ'', Function.comp_def]; ring
  have hψ''_pos (t : ℝ) (ht0 : 0 < t) (ht2 : t < 2) (ht1 : t ≠ 1) : 0 < ψ'' t := by
    have hprod_lt : t * (2 - t) < 1 := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ht1)]
    have hlog_sum_neg : Real.log t + Real.log (2 - t) < 0 := by
      rw [← Real.log_mul ht0.ne' (by linarith)]
      exact Real.log_neg (by positivity) hprod_lt
    rcases lt_or_gt_of_ne ht1 with hlt1 | hgt1
    · have hlog_neg : Real.log t < 0 := Real.log_neg ht0 hlt1
      have hlog_pos : 0 < Real.log (2 - t) := Real.log_pos (by linarith)
      have hden_lt : 4 * t * Real.sqrt t < 4 * (2 - t) * Real.sqrt (2 - t) := by
        have hsq : Real.sqrt t < Real.sqrt (2 - t) := Real.sqrt_lt_sqrt ht0.le (by linarith)
        have h1 : 4 * t * Real.sqrt t < 4 * (2 - t) * Real.sqrt t :=
          mul_lt_mul_of_pos_right (by linarith) (Real.sqrt_pos.mpr ht0)
        have h2 : 4 * (2 - t) * Real.sqrt t < 4 * (2 - t) * Real.sqrt (2 - t) :=
          mul_lt_mul_of_pos_left hsq (by linarith)
        linarith
      have hd1 : 0 < 4 * t * Real.sqrt t := by positivity
      have hd2 : 0 < 4 * (2 - t) * Real.sqrt (2 - t) := by positivity
      dsimp only [ψ'']
      rw [sub_pos, div_lt_div_iff₀ hd2 hd1]
      have hm1 : Real.log (2 - t) * (4 * t * Real.sqrt t) <
          (-Real.log t) * (4 * t * Real.sqrt t) :=
        mul_lt_mul_of_pos_right (by linarith) hd1
      have hm2 : (-Real.log t) * (4 * t * Real.sqrt t) <
          (-Real.log t) * (4 * (2 - t) * Real.sqrt (2 - t)) :=
        mul_lt_mul_of_pos_left hden_lt (by linarith)
      linarith
    · have hlog_pos : 0 < Real.log t := Real.log_pos hgt1
      have hlog_neg : Real.log (2 - t) < 0 := Real.log_neg (by linarith) (by linarith)
      have hden_lt : 4 * (2 - t) * Real.sqrt (2 - t) < 4 * t * Real.sqrt t := by
        have hsq : Real.sqrt (2 - t) < Real.sqrt t := Real.sqrt_lt_sqrt (by linarith) (by linarith)
        have h1 : 4 * (2 - t) * Real.sqrt (2 - t) < 4 * t * Real.sqrt (2 - t) :=
          mul_lt_mul_of_pos_right (by linarith) (Real.sqrt_pos.mpr (by linarith))
        have h2 : 4 * t * Real.sqrt (2 - t) < 4 * t * Real.sqrt t :=
          mul_lt_mul_of_pos_left hsq (by linarith)
        linarith
      have hd1 : 0 < 4 * t * Real.sqrt t := by positivity
      have hd2 : 0 < 4 * (2 - t) * Real.sqrt (2 - t) := by positivity
      dsimp only [ψ'']
      rw [sub_pos, div_lt_div_iff₀ hd2 hd1]
      have hm1 : Real.log (2 - t) * (4 * t * Real.sqrt t) <
          (-Real.log t) * (4 * t * Real.sqrt t) :=
        mul_lt_mul_of_pos_right (by linarith) hd1
      have hm2 : (-Real.log t) * (4 * t * Real.sqrt t) <
          (-Real.log t) * (4 * (2 - t) * Real.sqrt (2 - t)) :=
        mul_lt_mul_of_neg_left hden_lt (by linarith)
      linarith
  have hψ1 : ψ 1 = 0 := by dsimp only [ψ]; norm_num
  have hψ'1 : ψ' 1 = 0 := by dsimp only [ψ']; norm_num
  have hψu : ψ u = 0 := heq
  rcases lt_trichotomy u 1 with hlt | rfl | hgt
  · obtain ⟨c, hc, hcmv⟩ := exists_hasDerivAt_eq_slope ψ ψ' hlt
      (fun t ht ↦
        (hderiv1 t ⟨by linarith [hu0, ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt)
      fun t ht ↦ hderiv1 t ⟨by linarith [hu0, ht.1], by linarith [ht.2]⟩
    obtain ⟨d, hd, hdmv⟩ := exists_hasDerivAt_eq_slope ψ' ψ'' hc.2
      (fun t ht ↦
        (hderiv2 t
          ⟨by linarith [hu0, hc.1, ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt)
      fun t ht ↦ hderiv2 t ⟨by linarith [hu0, hc.1, ht.1], by linarith [ht.2]⟩
    have hd_pos : 0 < ψ'' d :=
      hψ''_pos d (by linarith [hu0, hc.1, hd.1]) (by linarith [hd.2]) (by linarith [hd.2])
    have hψ'c : ψ' c < 0 := by
      rw [hψ'1] at hdmv
      have hnum : (0 - ψ' c) / (1 - c) > 0 := by linarith
      have hden : 0 < 1 - c := by linarith [hc.2]
      have hmul := mul_pos hnum hden
      rw [div_mul_cancel₀ _ hden.ne'] at hmul; linarith
    rw [hψ1, hψu, sub_self, zero_div] at hcmv
    linarith
  · rfl
  · obtain ⟨c, hc, hcmv⟩ := exists_hasDerivAt_eq_slope ψ ψ' hgt
      (fun t ht ↦
        (hderiv1 t ⟨by linarith [ht.1], by linarith [hu2, ht.2]⟩).continuousAt.continuousWithinAt)
      fun t ht ↦ hderiv1 t ⟨by linarith [ht.1], by linarith [hu2, ht.2]⟩
    obtain ⟨d, hd, hdmv⟩ := exists_hasDerivAt_eq_slope ψ' ψ'' hc.1
      (fun t ht ↦
        (hderiv2 t
          ⟨by linarith [ht.1], by linarith [hu2, hc.2, ht.2]⟩).continuousAt.continuousWithinAt)
      fun t ht ↦ hderiv2 t ⟨by linarith [ht.1], by linarith [hu2, hc.2, ht.2]⟩
    have hd_pos : 0 < ψ'' d :=
      hψ''_pos d (by linarith [hd.1]) (by linarith [hd.2, hc.2, hu2]) (by linarith [hd.1])
    have hψ'c : 0 < ψ' c := by
      rw [hψ'1] at hdmv
      have hnum : (ψ' c - 0) / (c - 1) > 0 := by linarith
      have hden : 0 < c - 1 := by linarith [hc.1]
      have hmul := mul_pos hnum hden
      rw [div_mul_cancel₀ _ hden.ne'] at hmul; linarith
    rw [hψ1, hψu, sub_self, zero_div] at hcmv
    linarith

/-- On a two-state zero-diagonal swap chain (`IsTwoStateSwap T`), every positive function
achieving equality in the log-Sobolev inequality is constant. -/
theorem const_of_lsi_extremizer_of_isTwoStateSwap {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π)
    (hswap : IsTwoStateSwap T) {f : X → ℝ} (hf : ∀ x, 0 < f x)
    (hext : entropy π f = invLogSobolevConst T π * dirichletEnergy T π (fun x ↦ Real.sqrt (f x))) :
    ∃ c : ℝ, f = fun _ ↦ c := by
  classical
  have hcard2 := hswap.1
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  have huniv : (Finset.univ : Finset X) = {a, b} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
    rw [Finset.card_univ, hcard2, Finset.card_pair hab]
  have hoff (x y : X) (hxy : x ≠ y) : T x y = 1 := by
    have hx : x = a ∨ x = b := by simpa [huniv] using Finset.mem_univ x
    have hy : y = a ∨ y = b := by simpa [huniv] using Finset.mem_univ y
    have hrow := hT.row_sum x; rw [huniv, Finset.sum_pair hab] at hrow
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · linarith [hswap.2 x]
    · linarith [hswap.2 x]
    · exact absurd rfl hxy
  have hπab : π a = π b := by
    have hr := hrev a b; rw [hoff a b hab, hoff b a hab.symm, mul_one, mul_one] at hr; exact hr
  have hπsum : π a + π b = 1 := by
    have hs := hπ.sum_eq_one; rwa [huniv, Finset.sum_pair hab] at hs
  have hπa : π a = 1 / 2 := by linarith
  have hπb : π b = 1 / 2 := by linarith
  let g : X → ℝ := fun x ↦ Real.sqrt (f x / expectation π f)
  have hEf_pos : 0 < expectation π f := by
    rw [expectation_apply]
    exact (mul_pos (prob_pos hT hIrr hπ hrev a) (hf a)).trans_le
      (Finset.single_le_sum (fun x _ ↦ mul_nonneg (hπ.nonneg x) (hf x).le) (Finset.mem_univ a))
  have hg_pos (x : X) : 0 < g x := Real.sqrt_pos.mpr (div_pos (hf x) hEf_pos)
  have hg_sq (x : X) : g x ^ 2 = f x / expectation π f :=
    Real.sq_sqrt (div_nonneg (hf x).le hEf_pos.le)
  have hg_norm : g a ^ 2 + g b ^ 2 = 2 := by
    have hsum : expectation π (fun x ↦ g x ^ 2) = 1 := by
      calc expectation π (fun x ↦ g x ^ 2)
          = (∑ x : X, π x * f x) * (expectation π f)⁻¹ := by
            simp only [hg_sq, expectation_apply, div_eq_mul_inv, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 1 := by rw [← expectation_apply, mul_inv_cancel₀ hEf_pos.ne']
    rw [expectation_apply, huniv, Finset.sum_pair hab, hπa, hπb] at hsum
    linarith
  have hel := lsi_extremizer_euler_lagrange hT hIrr hπ hrev hf hext
  have hela := hel a; have helb := hel b
  dsimp only at hela helb
  have hgena : generator T g a = g b - g a := by
    rw [generator_apply, huniv, Finset.sum_pair hab, hswap.2 a, hoff a b hab]; ring
  have hgenb : generator T g b = g a - g b := by
    rw [generator_apply, huniv, Finset.sum_pair hab, hoff b a hab.symm, hswap.2 b]; ring
  rw [hgena] at hela; rw [hgenb] at helb
  have hlogsum : g a * Real.log (g a) + g b * Real.log (g b) = 0 := by linarith
  have hrew : Real.sqrt (g a ^ 2) * Real.log (g a ^ 2) +
      Real.sqrt (2 - g a ^ 2) * Real.log (2 - g a ^ 2) = 0 := by
    have hga : Real.sqrt (g a ^ 2) = g a := Real.sqrt_sq (hg_pos a).le
    have hgb : Real.sqrt (2 - g a ^ 2) = g b := by
      rw [show 2 - g a ^ 2 = g b ^ 2 by linarith]; exact Real.sqrt_sq (hg_pos b).le
    have hlog1 : Real.log (g a ^ 2) = 2 * Real.log (g a) := by
      rw [Real.log_pow]; push_cast; ring
    have hlog2 : Real.log (2 - g a ^ 2) = 2 * Real.log (g b) := by
      rw [show 2 - g a ^ 2 = g b ^ 2 by linarith, Real.log_pow]; push_cast; ring
    rw [hga, hgb, hlog1, hlog2]; linarith
  have hga_sq_eq : g a ^ 2 = 1 :=
    (sqrt_mul_log_add_symm_eq_zero_iff (sq_pos_of_pos (hg_pos a))
      (by linarith [sq_pos_of_pos (hg_pos b)])).mp hrew
  have hgb_sq_eq : g b ^ 2 = 1 := by linarith
  have hfab : f a = f b := by
    rw [hg_sq a, div_eq_one_iff_eq hEf_pos.ne'] at hga_sq_eq
    rw [hg_sq b, div_eq_one_iff_eq hEf_pos.ne'] at hgb_sq_eq
    linarith
  refine ⟨f a, funext fun x ↦ ?_⟩
  have hx : x = a ∨ x = b := by simpa [huniv] using Finset.mem_univ x
  rcases hx with rfl | rfl
  · rfl
  · exact hfab.symm

/-- **Theorem 1** (Section 1): If $f : X \to (0, \infty)$ achieves
equality in the discrete log-Sobolev inequality, then
$\mathrm{Lip}_T(\log f) \le 14 \log d$. -/
theorem lipConst_log_le_of_lsi_extremizer {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π)
    {f : X → ℝ} (hf : ∀ x, 0 < f x)
    (hext : entropy π f = invLogSobolevConst T π * dirichletEnergy T π (fun x ↦ Real.sqrt (f x))) :
    lipConst T (fun x ↦ Real.log (f x)) ≤ 14 * Real.log (sparsityParam T) := by
  classical
  have : Nonempty X := hπ.nonempty
  by_cases hconst : ∃ c : ℝ, f = fun _ ↦ c
  · rcases hconst with ⟨c, rfl⟩
    have hlip0 : lipConst T (fun _ : X ↦ Real.log c) = 0 :=
      le_antisymm ((lipConst_le_iff le_rfl).mpr fun _ _ _ ↦ by simp) (lipConst_nonneg _ _)
    rw [hlip0]
    exact mul_nonneg (by norm_num) (Real.log_nonneg (one_le_sparsityParam hT))
  · have hnotSwap : ¬ IsTwoStateSwap T := fun hsw ↦
      hconst (const_of_lsi_extremizer_of_isTwoStateSwap hT hIrr hπ hrev hsw hf hext)
    have hcard1 : Fintype.card X ≠ 1 := fun h1 ↦ by
      obtain ⟨x₀, hx₀⟩ := Fintype.card_eq_one_iff.mp h1
      exact hconst ⟨f x₀, funext fun x ↦ by rw [hx₀ x, hx₀ x₀]⟩
    have hd2 : 2 ≤ sparsityParam T :=
      (two_le_sparsityParam_iff hT hIrr hπ hrev).mpr ⟨hcard1, hnotSwap⟩
    have hd_pos : 0 < sparsityParam T := by linarith
    have hpos := prob_pos hT hIrr hπ hrev
    have hent_pos : 0 < entropy π f :=
      lt_of_le_of_ne (entropy_nonneg hπ fun x ↦ (hf x).le)
        (Ne.symm fun h0 ↦ hconst ((entropy_eq_zero_iff_const hπ hpos fun x ↦ (hf x).le).mp h0))
    have hls_pos : 0 < invLogSobolevConst T π := by
      by_contra! hle
      have h0 : invLogSobolevConst T π = 0 :=
        le_antisymm hle (invLogSobolevConst_nonneg hT hIrr hπ hrev)
      rw [h0, zero_mul] at hext
      linarith
    have hEf_pos : 0 < expectation π f := by
      obtain ⟨z₀⟩ := hπ.nonempty
      rw [expectation_apply]
      exact (mul_pos (hpos z₀) (hf z₀)).trans_le
        (Finset.single_le_sum (fun z _ ↦ mul_nonneg (hπ.nonneg z) (hf z).le) (Finset.mem_univ z₀))
    let g : X → ℝ := fun x ↦ Real.sqrt (f x / expectation π f)
    have hg_pos (x : X) : 0 < g x := Real.sqrt_pos.mpr (div_pos (hf x) hEf_pos)
    have hg_sq (x : X) : g x ^ 2 = f x / expectation π f :=
      Real.sq_sqrt (div_nonneg (hf x).le hEf_pos.le)
    have hlogg_eq (x : X) :
        Real.log (g x) = (1 / 2 : ℝ) * (Real.log (f x) - Real.log (expectation π f)) := by
      dsimp only [g]
      rw [Real.log_sqrt (div_nonneg (hf x).le hEf_pos.le), Real.log_div (hf x).ne' hEf_pos.ne']
      ring
    have hlip_rel : lipConst T (fun x ↦ Real.log (f x)) =
        2 * lipConst T (fun x ↦ Real.log (g x)) := by
      have hfn : (fun x ↦ Real.log (g x)) =
          (fun x ↦ (1 / 2 : ℝ) * Real.log (f x) + (-(1 / 2 : ℝ) * Real.log (expectation π f))) := by
        ext x; rw [hlogg_eq x]; ring
      rw [hfn, lipConst_add_const, lipConst_const_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      ring
    set ℓ : ℝ := lipConst T (fun x ↦ Real.log (g x))
    have hℓ_nn : 0 ≤ ℓ := lipConst_nonneg T _
    have hsym := hasSymmetricSupport_of_reversible hT hIrr hπ hrev
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨y₀, hy₀⟩ := exists_pos_entry_row hT x₀
    obtain ⟨x, y, hxy_pos, hxy_eq⟩ :=
      exists_pos_sub_eq_lipConst hsym ⟨x₀, y₀, hy₀⟩ (fun z ↦ Real.log (g z))
    have hexp_ell : Real.exp ℓ = g y / g x := by
      have hℓ_eq : ℓ = Real.log (g y) - Real.log (g x) := hxy_eq.symm
      rw [hℓ_eq, Real.exp_sub, Real.exp_log (hg_pos y), Real.exp_log (hg_pos x)]
    have hsum_ge : (sparsityParam T)⁻¹ * Real.exp ℓ ≤ ∑ z : X, T x z * (g z / g x) := by
      calc (sparsityParam T)⁻¹ * Real.exp ℓ
          ≤ T x y * (g y / g x) :=
            mul_le_mul (inv_sparsityParam_le_of_pos hxy_pos) hexp_ell.le (Real.exp_nonneg _)
              (hT.nonneg x y)
        _ ≤ ∑ z : X, T x z * (g z / g x) :=
            Finset.single_le_sum (fun z _ ↦ mul_nonneg (hT.nonneg x z)
              (div_nonneg (hg_pos z).le (hg_pos x).le)) (Finset.mem_univ y)
    have hel := lsi_extremizer_euler_lagrange hT hIrr hπ hrev hf hext x
    dsimp only at hel
    have hsum_eq : ∑ z : X, T x z * (g z / g x) =
        1 - (2 / invLogSobolevConst T π) * Real.log (g x) := by
      have hgen : generator T g x = g x * ((∑ z : X, T x z * (g z / g x)) - 1) := by
        rw [generator_apply]
        calc ∑ z : X, T x z * (g z - g x)
            = (∑ z : X, T x z * g z) - (∑ z : X, T x z) * g x := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = (∑ z : X, T x z * g z) - g x := by rw [hT.row_sum x, one_mul]
          _ = g x * ((∑ z : X, T x z * (g z / g x)) - 1) := by
              rw [mul_sub, mul_one, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun z _ ↦ ?_
              have hgx : g x ≠ 0 := (hg_pos x).ne'; field_simp [hgx]
      rw [hgen] at hel
      have hden : invLogSobolevConst T π * g x ≠ 0 := mul_ne_zero hls_pos.ne' (hg_pos x).ne'
      have h1 : (∑ z : X, T x z * (g z / g x)) - 1 =
          -(2 / invLogSobolevConst T π) * Real.log (g x) := by
        apply mul_left_cancel₀ hden
        calc invLogSobolevConst T π * g x * ((∑ z : X, T x z * (g z / g x)) - 1)
            = invLogSobolevConst T π * (g x * ((∑ z : X, T x z * (g z / g x)) - 1)) := by ring
          _ = -(2 * g x * Real.log (g x)) := by linarith
          _ = invLogSobolevConst T π * g x * (-(2 / invLogSobolevConst T π) * Real.log (g x)) := by
              have hls_ne : invLogSobolevConst T π ≠ 0 := hls_pos.ne'
              field_simp [hls_ne]
      linarith
    have hexists_ge_one : ∃ z₁ : X, 1 ≤ g z₁ := by
      by_contra! hlt1
      have hsum_lt : expectation π (fun z ↦ g z ^ 2) < 1 := by
        rw [expectation_apply, ← hπ.sum_eq_one]
        refine Finset.sum_lt_sum (fun z _ ↦ ?_) ⟨x₀, Finset.mem_univ x₀, ?_⟩
        · have hsq1 : g z ^ 2 ≤ 1 := by nlinarith [hg_pos z, hlt1 z]
          exact (mul_le_mul_of_nonneg_left hsq1 (hpos z).le).trans_eq (mul_one _)
        · have hsq1 : g x₀ ^ 2 < 1 := by nlinarith [hg_pos x₀, hlt1 x₀]
          exact (mul_lt_mul_of_pos_left hsq1 (hpos x₀)).trans_eq (mul_one _)
      have hnorm1 : expectation π (fun z ↦ g z ^ 2) = 1 := by
        calc expectation π (fun z ↦ g z ^ 2)
            = (∑ z : X, π z * f z) * (expectation π f)⁻¹ := by
              simp only [hg_sq, expectation_apply, div_eq_mul_inv, Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = 1 := by rw [← expectation_apply, mul_inv_cancel₀ hEf_pos.ne']
      linarith
    obtain ⟨z₁, hz₁⟩ := hexists_ge_one
    have hneg_log_le : -Real.log (g x) ≤ Real.sqrt 2 * ℓ * invLogSobolevConst T π := by
      have h0 : 0 ≤ Real.log (g z₁) := Real.log_nonneg hz₁
      have hsub := sub_le_lipConst_mul_graphDiam hIrr (fun z ↦ Real.log (g z)) z₁ x
      have hdiam := graphDiam_le_sqrt_two_mul_invLogSobolevConst hT hIrr hπ hrev
      calc -Real.log (g x) ≤ Real.log (g z₁) - Real.log (g x) := by linarith
        _ ≤ ℓ * (graphDiam T : ℝ) := hsub
        _ ≤ ℓ * (Real.sqrt 2 * invLogSobolevConst T π) :=
            mul_le_mul_of_nonneg_left hdiam hℓ_nn
        _ = Real.sqrt 2 * ℓ * invLogSobolevConst T π := by ring
    have hsum_le : ∑ z : X, T x z * (g z / g x) ≤ 1 + 2 * Real.sqrt 2 * ℓ := by
      rw [hsum_eq]
      have hmul : (2 / invLogSobolevConst T π) * (-Real.log (g x)) ≤
          (2 / invLogSobolevConst T π) * (Real.sqrt 2 * ℓ * invLogSobolevConst T π) :=
        mul_le_mul_of_nonneg_left hneg_log_le (by positivity)
      have hsimp : (2 / invLogSobolevConst T π) * (Real.sqrt 2 * ℓ * invLogSobolevConst T π) =
          2 * Real.sqrt 2 * ℓ := by
        have hls_ne : invLogSobolevConst T π ≠ 0 := hls_pos.ne'; field_simp [hls_ne]
      linarith
    have hlog_step :
        ℓ ≤ Real.log (sparsityParam T) + Real.log (1 + 2 * Real.sqrt 2 * ℓ) := by
      have hlhs :
          Real.log ((sparsityParam T)⁻¹ * Real.exp ℓ) = -Real.log (sparsityParam T) + ℓ := by
        rw [Real.log_mul (inv_ne_zero hd_pos.ne') (Real.exp_ne_zero _), Real.log_inv,
          Real.log_exp]
      have hrhs := Real.log_le_log (mul_pos (inv_pos.mpr hd_pos) (Real.exp_pos ℓ))
        (hsum_ge.trans hsum_le)
      linarith
    have hfour_sqrt : 1 ≤ 4 * Real.sqrt 2 := by
      have : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    have hlog_four_sqrt : Real.log (4 * Real.sqrt 2) = (5 / 2 : ℝ) * Real.log 2 := by
      have hsq : (4 * Real.sqrt 2) ^ 2 = (2 : ℝ) ^ (5 : ℕ) := by
        calc (4 * Real.sqrt 2) ^ 2 = 16 * Real.sqrt 2 ^ 2 := by ring
          _ = 16 * 2 := by rw [Real.sq_sqrt (by norm_num)]
          _ = (2 : ℝ) ^ (5 : ℕ) := by norm_num
      have h2 := congrArg Real.log hsq
      rw [Real.log_pow, Real.log_pow] at h2; push_cast at h2; linarith
    have hlog_arg : Real.log (1 + 2 * Real.sqrt 2 * ℓ) ≤ ℓ / 2 + (5 / 2 : ℝ) * Real.log 2 := by
      have h1 : 1 + 2 * Real.sqrt 2 * ℓ ≤ (4 * Real.sqrt 2) * (1 + ℓ / 2) := by linarith
      calc Real.log (1 + 2 * Real.sqrt 2 * ℓ)
          ≤ Real.log ((4 * Real.sqrt 2) * (1 + ℓ / 2)) :=
            Real.log_le_log (by positivity) h1
        _ = Real.log (4 * Real.sqrt 2) + Real.log (1 + ℓ / 2) :=
            Real.log_mul (by positivity) (by positivity)
        _ ≤ (5 / 2 : ℝ) * Real.log 2 + ℓ / 2 := by
            rw [hlog_four_sqrt]
            linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + ℓ / 2)]
        _ = ℓ / 2 + (5 / 2 : ℝ) * Real.log 2 := by ring
    have hlog2_le : Real.log 2 ≤ Real.log (sparsityParam T) := Real.log_le_log (by norm_num) hd2
    have hℓ_le : ℓ ≤ 7 * Real.log (sparsityParam T) := by linarith
    rw [hlip_rel]; linarith

private lemma four_le_fifteen_mul_log_two : (4 : ℝ) ≤ 15 * Real.log 2 := by
  have hexp : Real.exp 4 < (2 : ℝ) ^ (15 : ℕ) := by
    have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have he4 : Real.exp 4 ≤ (3 : ℝ) ^ (4 : ℕ) := by
      rw [show (4 : ℝ) = (4 : ℕ) • (1 : ℝ) by norm_num, Real.exp_nsmul]
      exact pow_le_pow_left₀ (Real.exp_nonneg 1) he1 4
    linarith [show (3 : ℝ) ^ (4 : ℕ) < (2 : ℝ) ^ (15 : ℕ) by norm_num]
  have hlog := Real.log_lt_log (Real.exp_pos 4) hexp
  rw [Real.log_exp, Real.log_pow] at hlog; push_cast at hlog; linarith

/-- **Theorem 2** (Section 1): For every finite irreducible reversible Markov chain with
$d \ge 2$,
$4\mathrm{t}_{\mathrm{MLS}}(T, \pi) \le \mathrm{t}_{\mathrm{LS}}(T, \pi) \le
15\mathrm{t}_{\mathrm{MLS}}(T, \pi)\log d$. -/
theorem invLogSobolevConst_bounds {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π)
    (hd : 2 ≤ sparsityParam T) :
    4 * invModLogSobolevConst T π ≤ invLogSobolevConst T π ∧
      invLogSobolevConst T π ≤ 15 * invModLogSobolevConst T π * Real.log (sparsityParam T) := by
  refine ⟨four_mul_invModLogSobolevConst_le_invLogSobolevConst hT hIrr hπ hrev, ?_⟩
  have hmls_nn := invModLogSobolevConst_nonneg hT hIrr hπ hrev
  by_cases hex : ∃ f : X → ℝ, (∀ x, 0 < f x) ∧
      entropy π f = invLogSobolevConst T π * dirichletEnergy T π (fun x ↦ Real.sqrt (f x)) ∧
      ¬ ∃ c : ℝ, f = fun _ ↦ c
  · rcases hex with ⟨f, hf, hext, hnc⟩
    have hE_ne : dirichletEnergy T π (fun x ↦ Real.sqrt (f x)) ≠ 0 := by
      intro hE0
      obtain ⟨c, hc⟩ :=
        (dirichletEnergy_eq_zero_iff_const hT hIrr hπ hrev (fun x ↦ Real.sqrt (f x))).mp hE0
      refine hnc ⟨c ^ 2, funext fun x ↦ ?_⟩
      have h1 := congrFun hc x
      rw [← Real.sq_sqrt (hf x).le, h1]
    have hE_pos : 0 < dirichletEnergy T π (fun x ↦ Real.sqrt (f x)) :=
      lt_of_le_of_ne (dirichletEnergy_nonneg hT.nonneg hπ.nonneg _) (Ne.symm hE_ne)
    have hchain : invLogSobolevConst T π * dirichletEnergy T π (fun x ↦ Real.sqrt (f x)) ≤
        (invModLogSobolevConst T π * phiCost (lipConst T (fun x ↦ Real.log (f x)))) *
          dirichletEnergy T π (fun x ↦ Real.sqrt (f x)) := by
      calc invLogSobolevConst T π * dirichletEnergy T π (fun x ↦ Real.sqrt (f x))
          = entropy π f := hext.symm
        _ ≤ invModLogSobolevConst T π * dirichletForm T π f (fun x ↦ Real.log (f x)) :=
            entropy_le_invModLogSobolevConst_mul hT hIrr hπ hrev hf
        _ ≤ invModLogSobolevConst T π *
              (phiCost (lipConst T (fun x ↦ Real.log (f x))) *
                dirichletEnergy T π (fun x ↦ Real.sqrt (f x))) :=
            mul_le_mul_of_nonneg_left (dirichletForm_log_le_phiCost hT.nonneg hπ.nonneg hf) hmls_nn
        _ = (invModLogSobolevConst T π * phiCost (lipConst T (fun x ↦ Real.log (f x)))) *
              dirichletEnergy T π (fun x ↦ Real.sqrt (f x)) := by ring
    have hls_le : invLogSobolevConst T π ≤
        invModLogSobolevConst T π * phiCost (lipConst T (fun x ↦ Real.log (f x))) :=
      le_of_mul_le_mul_right hchain hE_pos
    have hphi_le : phiCost (lipConst T (fun x ↦ Real.log (f x))) ≤
        15 * Real.log (sparsityParam T) :=
      (phiCost_monotoneOn (Set.mem_Ici.mpr (lipConst_nonneg _ _))
        (Set.mem_Ici.mpr (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))))
        (lipConst_log_le_of_lsi_extremizer hT hIrr hπ hrev hf hext)).trans
        (phiCost_fourteen_mul_log_le hd)
    calc invLogSobolevConst T π
        ≤ invModLogSobolevConst T π * phiCost (lipConst T (fun x ↦ Real.log (f x))) := hls_le
      _ ≤ invModLogSobolevConst T π * (15 * Real.log (sparsityParam T)) :=
          mul_le_mul_of_nonneg_left hphi_le hmls_nn
      _ = 15 * invModLogSobolevConst T π * Real.log (sparsityParam T) := by ring
  · have hno : ∀ f : X → ℝ, (∀ x, 0 < f x) →
        entropy π f = invLogSobolevConst T π * dirichletEnergy T π (fun x ↦ Real.sqrt (f x)) →
        ∃ c : ℝ, f = fun _ ↦ c := by
      intro f hf hext; by_contra hnc; exact hex ⟨f, hf, hext, hnc⟩
    have hdeg := invLogSobolevConst_eq_of_no_nonconst_extremizer hT hIrr hπ hrev hno
    have hlog2_le : Real.log 2 ≤ Real.log (sparsityParam T) := Real.log_le_log (by norm_num) hd
    calc invLogSobolevConst T π = 4 * invModLogSobolevConst T π := by linarith [hdeg.1, hdeg.2]
      _ ≤ (15 * Real.log 2) * invModLogSobolevConst T π :=
          mul_le_mul_of_nonneg_right four_le_fifteen_mul_log_two hmls_nn
      _ ≤ (15 * Real.log (sparsityParam T)) * invModLogSobolevConst T π :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog2_le (by norm_num)) hmls_nn
      _ = 15 * invModLogSobolevConst T π * Real.log (sparsityParam T) := by ring

/-- Corollary of Theorem 2 on any state space with at least three elements. -/
theorem invLogSobolevConst_bounds_of_three_le_card {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π)
    (hcard : 3 ≤ Fintype.card X) :
    4 * invModLogSobolevConst T π ≤ invLogSobolevConst T π ∧
      invLogSobolevConst T π ≤ 15 * invModLogSobolevConst T π * Real.log (sparsityParam T) :=
  invLogSobolevConst_bounds hT hIrr hπ hrev
    (two_le_sparsityParam_of_three_le_card hT hIrr hπ hrev hcard)

/-- Unconditional version of Theorem 2 valid for all finite irreducible reversible chains
(covering singletons and the two-state swap chain via `max (sparsityParam T) 2`). -/
theorem invLogSobolevConst_bounds_max_two {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π) :
    4 * invModLogSobolevConst T π ≤ invLogSobolevConst T π ∧
      invLogSobolevConst T π ≤
        15 * invModLogSobolevConst T π * Real.log (max (sparsityParam T) 2) := by
  by_cases hd : 2 ≤ sparsityParam T
  · rw [max_eq_left hd]; exact invLogSobolevConst_bounds hT hIrr hπ hrev hd
  · push Not at hd
    rw [max_eq_right hd.le]
    have : Nonempty X := hπ.nonempty
    have hnot2 : ¬ (Fintype.card X ≠ 1 ∧ ¬ IsTwoStateSwap T) :=
      mt (two_le_sparsityParam_iff hT hIrr hπ hrev).mpr (not_le.mpr hd)
    have hno : ∀ f : X → ℝ, (∀ x, 0 < f x) →
        entropy π f = invLogSobolevConst T π * dirichletEnergy T π (fun x ↦ Real.sqrt (f x)) →
        ∃ c : ℝ, f = fun _ ↦ c := by
      intro f hf hext
      by_cases hcard1 : Fintype.card X = 1
      · obtain ⟨x₀, hx₀⟩ := Fintype.card_eq_one_iff.mp hcard1
        exact ⟨f x₀, funext fun x ↦ by rw [hx₀ x, hx₀ x₀]⟩
      · have hsw : IsTwoStateSwap T := by
          by_contra hnsw; exact hnot2 ⟨hcard1, hnsw⟩
        exact const_of_lsi_extremizer_of_isTwoStateSwap hT hIrr hπ hrev hsw hf hext
    have hdeg := invLogSobolevConst_eq_of_no_nonconst_extremizer hT hIrr hπ hrev hno
    have hmls_nn := invModLogSobolevConst_nonneg hT hIrr hπ hrev
    refine ⟨four_mul_invModLogSobolevConst_le_invLogSobolevConst hT hIrr hπ hrev, ?_⟩
    calc invLogSobolevConst T π = 4 * invModLogSobolevConst T π := by linarith [hdeg.1, hdeg.2]
      _ ≤ (15 * Real.log 2) * invModLogSobolevConst T π :=
          mul_le_mul_of_nonneg_right four_le_fifteen_mul_log_two hmls_nn
      _ = 15 * invModLogSobolevConst T π * Real.log 2 := by ring

end TheoremOneAndTwo

/-! ### 2. Theorem 3 and Remark 1 -/

section CurvatureBounds

variable {X : Type*} [Fintype X]

private lemma one_le_three_halves_log_two : (1 : ℝ) ≤ (3 / 2 : ℝ) * Real.log 2 := by
  have hexp : Real.exp 2 < (2 : ℝ) ^ (3 : ℕ) := by
    have he2 : Real.exp 2 ≤ (2.7182818286 : ℝ) ^ (2 : ℕ) := by
      rw [show (2 : ℝ) = (2 : ℕ) • (1 : ℝ) by norm_num, Real.exp_nsmul]
      exact pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_d9.le 2
    linarith [show (2.7182818286 : ℝ) ^ (2 : ℕ) < (2 : ℝ) ^ (3 : ℕ) by norm_num]
  have hlog := Real.log_lt_log (Real.exp_pos 2) hexp
  rw [Real.log_exp, Real.log_pow] at hlog; push_cast at hlog; linarith

/-- **Theorem 3** (Section 1): Whenever `HasBakryEmeryCurvature T κ`
holds with $\kappa > 0$ and $d \ge 2$,
$\mathrm{t}_{\mathrm{LS}}(T, \pi) \le \frac{33 \log d}{\kappa}$. -/
theorem invLogSobolevConst_le_of_hasBakryEmeryCurvature {T : Matrix X X ℝ}
    (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π)
    (hrev : IsReversibleMeasure T π) {κ : ℝ} (hBE : HasBakryEmeryCurvature T κ) (hκ : 0 < κ)
    (hd : 2 ≤ sparsityParam T) :
    invLogSobolevConst T π ≤ 33 * Real.log (sparsityParam T) / κ := by
  have hlog2_le : Real.log 2 ≤ Real.log (sparsityParam T) := Real.log_le_log (by norm_num) hd
  by_cases hex : ∃ f : X → ℝ, (∀ x, 0 < f x) ∧
      entropy π f = invLogSobolevConst T π * dirichletEnergy T π (fun x ↦ Real.sqrt (f x)) ∧
      ¬ ∃ c : ℝ, f = fun _ ↦ c
  · rcases hex with ⟨f, hf, hext, hnc⟩
    have hE_ne : dirichletEnergy T π (fun x ↦ Real.sqrt (f x)) ≠ 0 := by
      intro hE0
      obtain ⟨c, hc⟩ :=
        (dirichletEnergy_eq_zero_iff_const hT hIrr hπ hrev (fun x ↦ Real.sqrt (f x))).mp hE0
      refine hnc ⟨c ^ 2, funext fun x ↦ ?_⟩
      have h1 := congrFun hc x
      rw [← Real.sq_sqrt (hf x).le, h1]
    have hE_pos : 0 < dirichletEnergy T π (fun x ↦ Real.sqrt (f x)) :=
      lt_of_le_of_ne (dirichletEnergy_nonneg hT.nonneg hπ.nonneg _) (Ne.symm hE_ne)
    have hbe_ent := entropy_le_of_hasBakryEmeryCurvature hT hIrr hπ hrev hBE hκ hf
    have hlip := lipConst_log_le_of_lsi_extremizer hT hIrr hπ hrev hf hext
    have hmul : invLogSobolevConst T π * dirichletEnergy T π (fun x ↦ Real.sqrt (f x)) ≤
        ((2 / κ) * (1 + 15 * Real.log (sparsityParam T))) *
          dirichletEnergy T π (fun x ↦ Real.sqrt (f x)) := by
      calc invLogSobolevConst T π * dirichletEnergy T π (fun x ↦ Real.sqrt (f x))
          = entropy π f := hext.symm
        _ ≤ (2 / κ) * (1 + Real.log (sparsityParam T) + lipConst T (fun x ↦ Real.log (f x))) *
              dirichletEnergy T π (fun x ↦ Real.sqrt (f x)) := hbe_ent
        _ ≤ ((2 / κ) * (1 + 15 * Real.log (sparsityParam T))) *
              dirichletEnergy T π (fun x ↦ Real.sqrt (f x)) := by
            refine mul_le_mul_of_nonneg_right ?_ hE_pos.le
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hls_le : invLogSobolevConst T π ≤ (2 / κ) * (1 + 15 * Real.log (sparsityParam T)) :=
      le_of_mul_le_mul_right hmul hE_pos
    have h1_le : (1 : ℝ) ≤ (3 / 2 : ℝ) * Real.log (sparsityParam T) :=
      one_le_three_halves_log_two.trans (mul_le_mul_of_nonneg_left hlog2_le (by norm_num))
    calc invLogSobolevConst T π
        ≤ (2 / κ) * (1 + 15 * Real.log (sparsityParam T)) := hls_le
      _ ≤ (2 / κ) * ((3 / 2 : ℝ) * Real.log (sparsityParam T) + 15 * Real.log (sparsityParam T)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 33 * Real.log (sparsityParam T) / κ := by ring
  · have hno : ∀ f : X → ℝ, (∀ x, 0 < f x) →
        entropy π f = invLogSobolevConst T π * dirichletEnergy T π (fun x ↦ Real.sqrt (f x)) →
        ∃ c : ℝ, f = fun _ ↦ c := by
      intro f hf hext; by_contra hnc; exact hex ⟨f, hf, hext, hnc⟩
    have hdeg := invLogSobolevConst_eq_of_no_nonconst_extremizer hT hIrr hπ hrev hno
    have hrt_le : relaxationTime T π ≤ 1 / κ :=
      (isLeast_relaxationTime hT hIrr hπ hrev).2
        ⟨by positivity, fun f ↦ l2Var_le_inv_mul_dirichletEnergy_of_hasBakryEmeryCurvature
          hT hIrr hπ hrev hBE hκ f⟩
    have h1_le : (1 : ℝ) ≤ (3 / 2 : ℝ) * Real.log (sparsityParam T) :=
      one_le_three_halves_log_two.trans (mul_le_mul_of_nonneg_left hlog2_le (by norm_num))
    calc invLogSobolevConst T π = 2 * relaxationTime T π := hdeg.1
      _ ≤ 2 * (1 / κ) := mul_le_mul_of_nonneg_left hrt_le zero_le_two
      _ ≤ (33 * Real.log (sparsityParam T)) * (1 / κ) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 33 * Real.log (sparsityParam T) / κ := by ring

/-- **Theorem 3** (Section 1) stated directly in terms of `bakryEmeryCurvature T` on a
nontrivial state space. -/
theorem invLogSobolevConst_le_of_bakryEmeryCurvature [Nontrivial X] {T : Matrix X X ℝ}
    (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π)
    (hrev : IsReversibleMeasure T π) (hκ : 0 < bakryEmeryCurvature T) (hd : 2 ≤ sparsityParam T) :
    invLogSobolevConst T π ≤ 33 * Real.log (sparsityParam T) / bakryEmeryCurvature T :=
  invLogSobolevConst_le_of_hasBakryEmeryCurvature hT hIrr hπ hrev
    (hasBakryEmeryCurvature_bakryEmeryCurvature hT hIrr hπ hrev) hκ hd

/-- Unconditional version of Theorem 3 valid for all nontrivial finite irreducible reversible
chains via `max (sparsityParam T) 2`. -/
theorem invLogSobolevConst_le_of_bakryEmeryCurvature_max_two [Nontrivial X] {T : Matrix X X ℝ}
    (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π)
    (hrev : IsReversibleMeasure T π) (hκ : 0 < bakryEmeryCurvature T) :
    invLogSobolevConst T π ≤ 33 * Real.log (max (sparsityParam T) 2) / bakryEmeryCurvature T := by
  by_cases hd : 2 ≤ sparsityParam T
  · rw [max_eq_left hd]; exact invLogSobolevConst_le_of_bakryEmeryCurvature hT hIrr hπ hrev hκ hd
  · push Not at hd
    rw [max_eq_right hd.le]
    have : Nonempty X := hπ.nonempty
    have hnot2 : ¬ (Fintype.card X ≠ 1 ∧ ¬ IsTwoStateSwap T) :=
      mt (two_le_sparsityParam_iff hT hIrr hπ hrev).mpr (not_le.mpr hd)
    have hcard1 : Fintype.card X ≠ 1 := Nat.ne_of_gt Fintype.one_lt_card
    have hsw : IsTwoStateSwap T := by by_contra hnsw; exact hnot2 ⟨hcard1, hnsw⟩
    have hno : ∀ f : X → ℝ, (∀ x, 0 < f x) →
        entropy π f = invLogSobolevConst T π * dirichletEnergy T π (fun x ↦ Real.sqrt (f x)) →
        ∃ c : ℝ, f = fun _ ↦ c :=
      fun _ hf hext ↦ const_of_lsi_extremizer_of_isTwoStateSwap hT hIrr hπ hrev hsw hf hext
    have hdeg := invLogSobolevConst_eq_of_no_nonconst_extremizer hT hIrr hπ hrev hno
    have hBE := hasBakryEmeryCurvature_bakryEmeryCurvature hT hIrr hπ hrev
    have hrt_le : relaxationTime T π ≤ 1 / bakryEmeryCurvature T :=
      (isLeast_relaxationTime hT hIrr hπ hrev).2
        ⟨by positivity, fun f ↦ l2Var_le_inv_mul_dirichletEnergy_of_hasBakryEmeryCurvature
          hT hIrr hπ hrev hBE hκ f⟩
    have h1_le : (1 : ℝ) ≤ (3 / 2 : ℝ) * Real.log 2 := one_le_three_halves_log_two
    calc invLogSobolevConst T π = 2 * relaxationTime T π := hdeg.1
      _ ≤ 2 * (1 / bakryEmeryCurvature T) := mul_le_mul_of_nonneg_left hrt_le zero_le_two
      _ ≤ (33 * Real.log 2) * (1 / bakryEmeryCurvature T) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 33 * Real.log 2 / bakryEmeryCurvature T := by ring

/-- Unconditional version of Theorem 3 (`HasBakryEmeryCurvature`) valid for all finite
irreducible reversible chains via `max (sparsityParam T) 2`. -/
theorem invLogSobolevConst_le_of_hasBakryEmeryCurvature_max_two {T : Matrix X X ℝ}
    (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π)
    (hrev : IsReversibleMeasure T π) {κ : ℝ} (hBE : HasBakryEmeryCurvature T κ) (hκ : 0 < κ) :
    invLogSobolevConst T π ≤ 33 * Real.log (max (sparsityParam T) 2) / κ := by
  by_cases hnt : Nontrivial X
  · have hle_κ : κ ≤ bakryEmeryCurvature T :=
      (le_bakryEmeryCurvature_iff hT hIrr hπ hrev κ).mpr hBE
    have hle := invLogSobolevConst_le_of_bakryEmeryCurvature_max_two hT hIrr hπ hrev
      (lt_of_lt_of_le hκ hle_κ)
    have hlog_nn : 0 ≤ Real.log (max (sparsityParam T) 2) :=
      Real.log_nonneg (by linarith [le_max_right (sparsityParam T) 2])
    exact hle.trans (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hlog_nn) hκ hle_κ)
  · have : Subsingleton X := not_nontrivial_iff_subsingleton.mp hnt
    rw [invLogSobolevConst_of_subsingleton hT hIrr hπ hrev]
    exact div_nonneg (mul_nonneg (by norm_num)
      (Real.log_nonneg (by linarith [le_max_right (sparsityParam T) 2]))) hκ.le

/-- **Remark 1 (Sparse chains — LSI/MLSI)**: if $2 \le d \le D$, then
$\mathrm{t}_{\mathrm{LS}}(T, \pi) \le 15 \mathrm{t}_{\mathrm{MLS}}(T, \pi) \log D$. -/
theorem invLogSobolevConst_le_of_sparsityParam_le {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π)
    {D : ℝ} (hd : 2 ≤ sparsityParam T) (hD : sparsityParam T ≤ D) :
    invLogSobolevConst T π ≤ 15 * invModLogSobolevConst T π * Real.log D := by
  have hlog : Real.log (sparsityParam T) ≤ Real.log D := Real.log_le_log (by linarith) hD
  have hmls_nn := invModLogSobolevConst_nonneg hT hIrr hπ hrev
  calc invLogSobolevConst T π
      ≤ 15 * invModLogSobolevConst T π * Real.log (sparsityParam T) :=
        (invLogSobolevConst_bounds hT hIrr hπ hrev hd).2
    _ ≤ 15 * invModLogSobolevConst T π * Real.log D :=
        mul_le_mul_of_nonneg_left hlog (by positivity)

/-- **Remark 1 (Sparse chains — curvature)**: if $2 \le d \le D$ and $\kappa > 0$, then
$\mathrm{t}_{\mathrm{LS}}(T, \pi) \le \frac{33 \log D}{\kappa}$. -/
theorem invLogSobolevConst_le_of_hasBakryEmeryCurvature_of_sparsityParam_le {T : Matrix X X ℝ}
    (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π)
    (hrev : IsReversibleMeasure T π) {κ D : ℝ} (hBE : HasBakryEmeryCurvature T κ) (hκ : 0 < κ)
    (hd : 2 ≤ sparsityParam T) (hD : sparsityParam T ≤ D) :
    invLogSobolevConst T π ≤ 33 * Real.log D / κ := by
  have hlog : Real.log (sparsityParam T) ≤ Real.log D := Real.log_le_log (by linarith) hD
  calc invLogSobolevConst T π
      ≤ 33 * Real.log (sparsityParam T) / κ :=
        invLogSobolevConst_le_of_hasBakryEmeryCurvature hT hIrr hπ hrev hBE hκ hd
    _ ≤ 33 * Real.log D / κ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by norm_num)) hκ.le

/-- **Remark 1 (Sparse chains — unconditional LSI/MLSI for `2 ≤ D`)**: if $d \le D$ and
$2 \le D$, then $\mathrm{t}_{\mathrm{LS}}(T, \pi) \le 15 \mathrm{t}_{\mathrm{MLS}}(T, \pi) \log D$.
-/
theorem invLogSobolevConst_le_of_sparsityParam_le_of_two_le {T : Matrix X X ℝ}
    (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π)
    (hrev : IsReversibleMeasure T π) {D : ℝ} (hD2 : 2 ≤ D) (hD : sparsityParam T ≤ D) :
    invLogSobolevConst T π ≤ 15 * invModLogSobolevConst T π * Real.log D := by
  have hmax : max (sparsityParam T) 2 ≤ D := max_le hD hD2
  have hlog : Real.log (max (sparsityParam T) 2) ≤ Real.log D :=
    Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_right _ _)) hmax
  have hmls_nn := invModLogSobolevConst_nonneg hT hIrr hπ hrev
  calc invLogSobolevConst T π
      ≤ 15 * invModLogSobolevConst T π * Real.log (max (sparsityParam T) 2) :=
        (invLogSobolevConst_bounds_max_two hT hIrr hπ hrev).2
    _ ≤ 15 * invModLogSobolevConst T π * Real.log D :=
        mul_le_mul_of_nonneg_left hlog (by positivity)

/-- **Remark 1 (Sparse chains — unconditional curvature for `2 ≤ D`)**: if $d \le D$,
$2 \le D$, and $\kappa > 0$, then $\mathrm{t}_{\mathrm{LS}}(T, \pi) \le \frac{33 \log D}{\kappa}$.
-/
theorem invLogSobolevConst_le_of_hasBakryEmeryCurvature_of_two_le
    {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible) {π : X → ℝ}
    (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π) {κ D : ℝ}
    (hBE : HasBakryEmeryCurvature T κ) (hκ : 0 < κ) (hD2 : 2 ≤ D) (hD : sparsityParam T ≤ D) :
    invLogSobolevConst T π ≤ 33 * Real.log D / κ := by
  have hmax : max (sparsityParam T) 2 ≤ D := max_le hD hD2
  have hlog : Real.log (max (sparsityParam T) 2) ≤ Real.log D :=
    Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_right _ _)) hmax
  calc invLogSobolevConst T π
      ≤ 33 * Real.log (max (sparsityParam T) 2) / κ :=
        invLogSobolevConst_le_of_hasBakryEmeryCurvature_max_two hT hIrr hπ hrev hBE hκ
    _ ≤ 33 * Real.log D / κ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by norm_num)) hκ.le

end CurvatureBounds

/-! ### 3. Additive reversibilization (Remark 3) and Conjecture 1 -/

section ReversibilizationAndConjecture

/-- Additive reversibilization
$\widehat{T}(x, y) := \frac{\pi(x)T(x, y) + \pi(y)T(y, x)}{2\pi(x)}$ of a transition matrix $T$
with respect to a stationary distribution $\pi$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def additiveReversibilization {X : Type*} (T : Matrix X X ℝ) (π : X → ℝ) :
    Matrix X X ℝ :=
  Matrix.of fun x y ↦ (π x * T x y + π y * T y x) / (2 * π x)
lemma additiveReversibilization_def {X : Type*} (T : Matrix X X ℝ) (π : X → ℝ) :
    additiveReversibilization T π =
      Matrix.of fun x y ↦ (π x * T x y + π y * T y x) / (2 * π x) := rfl
@[simp] lemma additiveReversibilization_apply {X : Type*} (T : Matrix X X ℝ) (π : X → ℝ) (x y : X) :
    additiveReversibilization T π x y = (π x * T x y + π y * T y x) / (2 * π x) := rfl

/-- Detailed balance of the additive reversibilization $\widehat{T}$ with respect to $\pi$. -/
theorem isReversibleMeasure_additiveReversibilization {X : Type*} (T : Matrix X X ℝ)
    {π : X → ℝ} (hpos : ∀ x, 0 < π x) :
    IsReversibleMeasure (additiveReversibilization T π) π := fun x y ↦ by
  simp only [additiveReversibilization_apply]
  have hpx : π x ≠ 0 := (hpos x).ne'; have hpy : π y ≠ 0 := (hpos y).ne'
  field_simp [hpx, hpy]; ring

section FiniteReversibilization

variable {X : Type*} [Fintype X]

/-- The additive reversibilization $\widehat{T}$ is row-stochastic whenever $T$ is
row-stochastic and $\pi$ is a strictly positive stationary measure for $T$. -/
theorem isStochasticMatrix_additiveReversibilization {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    {π : X → ℝ} (hπ : IsProbDist π) (hpos : ∀ x, 0 < π x) (hstat : IsStationaryMeasure T π) :
    IsStochasticMatrix (additiveReversibilization T π) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · exact div_nonneg (add_nonneg (mul_nonneg (hπ.nonneg x) (hT.nonneg x y))
      (mul_nonneg (hπ.nonneg y) (hT.nonneg y x))) (by linarith [hpos x])
  · simp only [additiveReversibilization_apply, ← Finset.sum_div, Finset.sum_add_distrib,
      ← Finset.mul_sum, hT.row_sum x, mul_one]
    have hst : ∑ y : X, π y * T y x = π x := by
      simpa [Matrix.vecMul, dotProduct] using congrFun hstat x
    rw [hst]
    have hpx : π x ≠ 0 := (hpos x).ne'; field_simp [hpx]; ring

/-- Irreducibility is preserved under additive reversibilization $\widehat{T}$. -/
theorem isIrreducible_additiveReversibilization {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π) (hpos : ∀ x, 0 < π x)
    (hstat : IsStationaryMeasure T π) :
    (additiveReversibilization T π).IsIrreducible := by
  classical
  have hThat := isStochasticMatrix_additiveReversibilization hT hπ hpos hstat
  refine (Matrix.isIrreducible_iff_exists_pow_pos hThat.nonneg).mpr fun x y ↦ ?_
  obtain ⟨n, hn_pos, hn⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hIrr.nonneg).mp hIrr x y
  refine ⟨n, hn_pos, ?_⟩
  have hle : ∀ k : ℕ, ∀ u v : X, (1 / 2 : ℝ) ^ k * (T ^ k) u v ≤
      ((additiveReversibilization T π) ^ k) u v := fun k ↦ by
    induction k with
    | zero =>
      intro u v
      by_cases huv : u = v <;> simp [huv]
    | succ m ih =>
      intro u v
      rw [pow_succ, pow_succ, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      have hden : 0 < 2 * π w := by linarith [hpos w]
      have hstep : (1 / 2 : ℝ) * T w v ≤ additiveReversibilization T π w v := by
        simp only [additiveReversibilization_apply]
        rw [le_div_iff₀ hden]
        nlinarith [hpos w, hπ.nonneg v, hT.nonneg v w]
      have h1 : 0 ≤ (1 / 2 : ℝ) ^ m * (T ^ m) u w :=
        mul_nonneg (by positivity) (Matrix.pow_apply_nonneg hT.nonneg m u w)
      have h2 : 0 ≤ (1 / 2 : ℝ) * T w v := mul_nonneg (by norm_num) (hT.nonneg w v)
      calc (1 / 2 : ℝ) ^ (m + 1) * ((T ^ m) u w * T w v)
          = ((1 / 2 : ℝ) ^ m * (T ^ m) u w) * ((1 / 2 : ℝ) * T w v) := by ring
        _ ≤ ((additiveReversibilization T π) ^ m) u w * additiveReversibilization T π w v :=
            mul_le_mul (ih u w) hstep h2 (Matrix.pow_apply_nonneg hThat.nonneg m u w)
  exact (mul_pos (by positivity) hn).trans_le (hle n x y)

/-- Invariance of the Dirichlet energy $\mathcal{E}_{\widehat{T}}(f) = \mathcal{E}_T(f)$
under additive reversibilization (**Remark 3**). -/
theorem dirichletEnergy_additiveReversibilization (T : Matrix X X ℝ)
    {π : X → ℝ} (hpos : ∀ x, 0 < π x) (f : X → ℝ) :
    dirichletEnergy (additiveReversibilization T π) π f = dirichletEnergy T π f := by
  simp only [dirichletEnergy_apply, expectation_apply, carreDuChamp_apply,
    additiveReversibilization_apply]
  have hrow (x : X) :
      π x * ((1 / 2 : ℝ) * ∑ y : X, ((π x * T x y + π y * T y x) / (2 * π x)) * (f y - f x) ^ 2) =
        (1 / 4 : ℝ) * (∑ y : X, π x * T x y * (f y - f x) ^ 2) +
          (1 / 4 : ℝ) * (∑ y : X, π y * T y x * (f y - f x) ^ 2) := by
    have hpt (y : X) :
        π x * ((1 / 2 : ℝ) * (((π x * T x y + π y * T y x) / (2 * π x)) * (f y - f x) ^ 2)) =
          (1 / 4 : ℝ) * (π x * T x y * (f y - f x) ^ 2) +
            (1 / 4 : ℝ) * (π y * T y x * (f y - f x) ^ 2) := by
      have hpx : π x ≠ 0 := (hpos x).ne'; field_simp [hpx]; ring
    calc π x * ((1 / 2 : ℝ) * ∑ y : X, ((π x * T x y + π y * T y x) / (2 * π x)) * (f y - f x) ^ 2)
        = ∑ y : X, π x * ((1 / 2 : ℝ) *
            (((π x * T x y + π y * T y x) / (2 * π x)) * (f y - f x) ^ 2)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
      _ = ∑ y : X, ((1 / 4 : ℝ) * (π x * T x y * (f y - f x) ^ 2) +
            (1 / 4 : ℝ) * (π y * T y x * (f y - f x) ^ 2)) :=
          Finset.sum_congr rfl fun y _ ↦ hpt y
      _ = (1 / 4 : ℝ) * (∑ y : X, π x * T x y * (f y - f x) ^ 2) +
            (1 / 4 : ℝ) * (∑ y : X, π y * T y x * (f y - f x) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  simp_rw [hrow, Finset.sum_add_distrib]
  have hswap : (∑ x : X, (1 / 4 : ℝ) * ∑ y : X, π y * T y x * (f y - f x) ^ 2) =
      ∑ x : X, (1 / 4 : ℝ) * ∑ y : X, π x * T x y * (f y - f x) ^ 2 := by
    simp_rw [← Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  calc (1 / 4 : ℝ) * (∑ y : X, π x * T x y * (f y - f x) ^ 2) +
        (1 / 4 : ℝ) * (∑ y : X, π x * T x y * (f y - f x) ^ 2)
      = ∑ y : X, (1 / 2 : ℝ) * (π x * T x y * (f y - f x) ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = π x * ((1 / 2 : ℝ) * ∑ y : X, T x y * (f y - f x) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Invariance of the inverse log-Sobolev constant
$\mathrm{t}_{\mathrm{LS}}(\widehat{T}, \pi) = \mathrm{t}_{\mathrm{LS}}(T, \pi)$ under additive
reversibilization (**Remark 3**). -/
theorem invLogSobolevConst_additiveReversibilization (T : Matrix X X ℝ)
    {π : X → ℝ} (hpos : ∀ x, 0 < π x) :
    invLogSobolevConst (additiveReversibilization T π) π = invLogSobolevConst T π := by
  simp only [invLogSobolevConst_def, dirichletEnergy_additiveReversibilization T hpos]

private lemma prob_pos_of_stationary {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π) (hstat : IsStationaryMeasure T π)
    (x : X) : 0 < π x :=
  (congrFun (Matrix.eq_stationaryDist_of_isStationaryMeasure hT hIrr hstat hπ) x).symm ▸
    Matrix.stationaryDist_pos hIrr x

/-- **Remark 3 (Theorem 1 under additive reversibilization)**: For any possibly non-reversible
irreducible row-stochastic chain $T$ with stationary law $\pi$, every positive LSI extremizer $f$
satisfies $\mathrm{Lip}_{\widehat{T}}(\log f) \le 14 \log \widehat{d}$. -/
theorem lipConst_additiveReversibilization_log_le_of_lsi_extremizer {T : Matrix X X ℝ}
    (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π)
    (hstat : IsStationaryMeasure T π) {f : X → ℝ} (hf : ∀ x, 0 < f x)
    (hext : entropy π f = invLogSobolevConst T π * dirichletEnergy T π (fun x ↦ Real.sqrt (f x))) :
    lipConst (additiveReversibilization T π) (fun x ↦ Real.log (f x)) ≤
      14 * Real.log (sparsityParam (additiveReversibilization T π)) := by
  have hpos := prob_pos_of_stationary hT hIrr hπ hstat
  have hexthat : entropy π f = invLogSobolevConst (additiveReversibilization T π) π *
      dirichletEnergy (additiveReversibilization T π) π (fun x ↦ Real.sqrt (f x)) := by
    rw [invLogSobolevConst_additiveReversibilization T hpos,
      dirichletEnergy_additiveReversibilization T hpos]; exact hext
  exact lipConst_log_le_of_lsi_extremizer
    (isStochasticMatrix_additiveReversibilization hT hπ hpos hstat)
    (isIrreducible_additiveReversibilization hT hIrr hπ hpos hstat)
    hπ (isReversibleMeasure_additiveReversibilization T hpos) hf hexthat

/-- Exact invariance of the symmetrized bilinear form
`dirichletForm (additiveReversibilization T π) π f g = dirichletForm T π f g`. -/
theorem dirichletForm_additiveReversibilization (T : Matrix X X ℝ)
    {π : X → ℝ} (hpos : ∀ x, 0 < π x) (f g : X → ℝ) :
    dirichletForm (additiveReversibilization T π) π f g = dirichletForm T π f g := by
  simp only [dirichletForm_apply, additiveReversibilization_apply]
  have hrow (x : X) :
      π x * ((1 / 2 : ℝ) * ∑ y : X,
          ((π x * T x y + π y * T y x) / (2 * π x)) * (f y - f x) * (g y - g x)) =
        (1 / 4 : ℝ) * (∑ y : X, π x * T x y * (f y - f x) * (g y - g x)) +
          (1 / 4 : ℝ) * (∑ y : X, π y * T y x * (f y - f x) * (g y - g x)) := by
    have hpt (y : X) :
        π x * ((1 / 2 : ℝ) * (((π x * T x y + π y * T y x) / (2 * π x)) *
            (f y - f x) * (g y - g x))) =
          (1 / 4 : ℝ) * (π x * T x y * (f y - f x) * (g y - g x)) +
            (1 / 4 : ℝ) * (π y * T y x * (f y - f x) * (g y - g x)) := by
      have hpx : π x ≠ 0 := (hpos x).ne'; field_simp [hpx]; ring
    calc π x * ((1 / 2 : ℝ) * ∑ y : X,
            ((π x * T x y + π y * T y x) / (2 * π x)) * (f y - f x) * (g y - g x))
        = ∑ y : X, π x * ((1 / 2 : ℝ) *
            (((π x * T x y + π y * T y x) / (2 * π x)) * (f y - f x) * (g y - g x))) := by
          rw [Finset.mul_sum, Finset.mul_sum]
      _ = ∑ y : X, ((1 / 4 : ℝ) * (π x * T x y * (f y - f x) * (g y - g x)) +
            (1 / 4 : ℝ) * (π y * T y x * (f y - f x) * (g y - g x))) :=
          Finset.sum_congr rfl fun y _ ↦ hpt y
      _ = (1 / 4 : ℝ) * (∑ y : X, π x * T x y * (f y - f x) * (g y - g x)) +
            (1 / 4 : ℝ) * (∑ y : X, π y * T y x * (f y - f x) * (g y - g x)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  simp_rw [hrow, Finset.sum_add_distrib]
  have hswap : (∑ x : X, (1 / 4 : ℝ) * ∑ y : X, π y * T y x * (f y - f x) * (g y - g x)) =
      ∑ x : X, (1 / 4 : ℝ) * ∑ y : X, π x * T x y * (f y - f x) * (g y - g x) := by
    simp_rw [← Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  calc (1 / 4 : ℝ) * (∑ y : X, π x * T x y * (f y - f x) * (g y - g x)) +
        (1 / 4 : ℝ) * (∑ y : X, π x * T x y * (f y - f x) * (g y - g x))
      = ∑ y : X, (1 / 2 : ℝ) * (π x * T x y * (f y - f x) * (g y - g x)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = π x * ((1 / 2 : ℝ) * ∑ y : X, T x y * (f y - f x) * (g y - g x)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Factor-$2$ comparison for the symmetrized bilinear form `dirichletForm` (which in fact
satisfies exact equality `dirichletForm_additiveReversibilization`); see
`genDirichletForm_le_two_mul_additiveReversibilization_log` for the non-trivial Remark 3
inequality on the non-reversible generator Dirichlet form $-\mathbf{E}_\pi[(\mathcal{L}_T f)
\log f]$. -/
theorem dirichletForm_le_two_mul_additiveReversibilization_log {T : Matrix X X ℝ}
    (hT : IsStochasticMatrix T) {π : X → ℝ} (hπ : IsProbDist π) (hpos : ∀ x, 0 < π x)
    {f : X → ℝ} (hf : ∀ x, 0 < f x) :
    dirichletForm T π f (fun x ↦ Real.log (f x)) ≤
      2 * dirichletForm (additiveReversibilization T π) π f (fun x ↦ Real.log (f x)) := by
  have _ := hT
  rw [dirichletForm_additiveReversibilization T hpos]
  have hnn := dirichletForm_log_nonneg hT.nonneg hπ.nonneg hf
  linarith

private lemma stationary_sum_eq {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    {π : X → ℝ} (hstat : IsStationaryMeasure T π) (h : X → ℝ) :
    ∑ x : X, ∑ y : X, π x * T x y * h y = ∑ x : X, ∑ y : X, π x * T x y * h x := by
  calc ∑ x : X, ∑ y : X, π x * T x y * h y
      = ∑ y : X, (∑ x : X, π x * T x y) * h y := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ ↦ by rw [Finset.sum_mul]
    _ = ∑ y : X, π y * h y := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hst : ∑ x : X, π x * T x y = π y := by
          simpa [Matrix.vecMul, dotProduct] using congrFun hstat y
        rw [hst]
    _ = ∑ x : X, (∑ y : X, T x y) * (π x * h x) := by
        refine Finset.sum_congr rfl fun x _ ↦ by rw [hT.row_sum x, one_mul]
    _ = ∑ x : X, ∑ y : X, π x * T x y * h x := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Invariance of the quadratic generator Dirichlet energy
$\mathcal{E}^{\mathrm{gen}}_T(f, f) = \mathcal{E}_T(f)$ for any stationary chain (**Remark 3**).
-/
theorem genDirichletForm_self_eq_dirichletEnergy {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    {π : X → ℝ} (hstat : IsStationaryMeasure T π) (f : X → ℝ) :
    genDirichletForm T π f f = dirichletEnergy T π f := by
  have hgen : 2 * genDirichletForm T π f f =
      ∑ x : X, ∑ y : X, π x * T x y * (2 * f x ^ 2 - 2 * f x * f y) := by
    simp only [genDirichletForm_apply, generator_apply, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdir : 2 * dirichletEnergy T π f =
      ∑ x : X, ∑ y : X, π x * T x y * (f y ^ 2 - 2 * f x * f y + f x ^ 2) := by
    simp only [dirichletEnergy_apply, expectation_apply, carreDuChamp_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsq : ∑ x : X, ∑ y : X, π x * T x y * f y ^ 2 =
      ∑ x : X, ∑ y : X, π x * T x y * f x ^ 2 :=
    stationary_sum_eq hT hstat (fun x ↦ f x ^ 2)
  have hdiff : 2 * dirichletEnergy T π f - 2 * genDirichletForm T π f f = 0 := by
    rw [hdir, hgen]
    have hsplit1 : (∑ x : X, ∑ y : X, π x * T x y * (f y ^ 2 - 2 * f x * f y + f x ^ 2)) =
        (∑ x : X, ∑ y : X, π x * T x y * f y ^ 2) +
          (∑ x : X, ∑ y : X, π x * T x y * (-2 * f x * f y + f x ^ 2)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsplit2 : (∑ x : X, ∑ y : X, π x * T x y * (2 * f x ^ 2 - 2 * f x * f y)) =
        (∑ x : X, ∑ y : X, π x * T x y * f x ^ 2) +
          (∑ x : X, ∑ y : X, π x * T x y * (-2 * f x * f y + f x ^ 2)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit1, hsplit2, hsq, sub_self]
  linarith

/-- Non-reversible lower bound
$2\mathcal{E}_T(\sqrt{f}) \le \mathcal{E}^{\mathrm{gen}}_T(f, \log f)$
for any stationary Markov chain and strictly positive $f$. -/
theorem two_mul_dirichletEnergy_sqrt_le_genDirichletForm_log {T : Matrix X X ℝ}
    (hT : IsStochasticMatrix T) {π : X → ℝ} (hπ_nn : ∀ x, 0 ≤ π x)
    (hstat : IsStationaryMeasure T π) {f : X → ℝ} (hf : ∀ x, 0 < f x) :
    2 * dirichletEnergy T π (fun x ↦ Real.sqrt (f x)) ≤
      genDirichletForm T π f (fun x ↦ Real.log (f x)) := by
  have hgen : genDirichletForm T π f (fun x ↦ Real.log (f x)) =
      ∑ x : X, ∑ y : X, π x * T x y * ((f x - f y) * Real.log (f x)) := by
    simp only [genDirichletForm_apply, generator_apply, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlin := stationary_sum_eq hT hstat f
  have hflog := stationary_sum_eq hT hstat (fun x ↦ f x * Real.log (f x))
  have hgen_gibbs : genDirichletForm T π f (fun x ↦ Real.log (f x)) =
      ∑ x : X, ∑ y : X, π x * T x y *
        (f y * (Real.log (f y) - Real.log (f x)) + f x - f y) := by
    rw [hgen]
    have hsplit : (∑ x : X, ∑ y : X, π x * T x y *
          (f y * (Real.log (f y) - Real.log (f x)) + f x - f y)) =
        (∑ x : X, ∑ y : X, π x * T x y * (f y * Real.log (f y))) -
          (∑ x : X, ∑ y : X, π x * T x y * (f y * Real.log (f x))) +
          ((∑ x : X, ∑ y : X, π x * T x y * f x) -
            (∑ x : X, ∑ y : X, π x * T x y * f y)) := by
      simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, hflog, hlin, sub_self, add_zero]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsqrt : 2 * dirichletEnergy T π (fun x ↦ Real.sqrt (f x)) =
      ∑ x : X, ∑ y : X, π x * T x y * (Real.sqrt (f y) - Real.sqrt (f x)) ^ 2 := by
    simp only [dirichletEnergy_apply, expectation_apply, carreDuChamp_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsqrt, hgen_gibbs]
  refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hπ_nn x) (hT.nonneg x y))
  set u : ℝ := Real.sqrt (f x)
  set v : ℝ := Real.sqrt (f y)
  have hu : 0 < u := Real.sqrt_pos.mpr (hf x)
  have hv : 0 < v := Real.sqrt_pos.mpr (hf y)
  have husq : u ^ 2 = f x := Real.sq_sqrt (hf x).le
  have hvsq : v ^ 2 = f y := Real.sq_sqrt (hf y).le
  have hlog := Real.log_le_sub_one_of_pos (div_pos hu hv)
  rw [Real.log_div hu.ne' hv.ne'] at hlog
  have hmul : 2 * v ^ 2 * (Real.log u - Real.log v) ≤ 2 * v ^ 2 * (u / v - 1) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  have hrhs : 2 * v ^ 2 * (u / v - 1) = 2 * u * v - 2 * v ^ 2 := by
    field_simp [hv.ne']
  have hlog_fx : Real.log (f x) = 2 * Real.log u := by
    rw [← husq, Real.log_pow]; push_cast; ring
  have hlog_fy : Real.log (f y) = 2 * Real.log v := by
    rw [← hvsq, Real.log_pow]; push_cast; ring
  rw [hlog_fx, hlog_fy, ← husq, ← hvsq]
  linarith

/-- Nonnegativity of the non-reversible entropy dissipation
$\mathcal{E}^{\mathrm{gen}}_T(f, \log f) = -\mathbf{E}_\pi[(\mathcal{L}_T f)\log f] \ge 0$ for
any stationary Markov chain and strictly positive $f$. -/
theorem genDirichletForm_log_nonneg {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    {π : X → ℝ} (hπ_nn : ∀ x, 0 ≤ π x) (hstat : IsStationaryMeasure T π)
    {f : X → ℝ} (hf : ∀ x, 0 < f x) :
    0 ≤ genDirichletForm T π f (fun x ↦ Real.log (f x)) :=
  (mul_nonneg zero_le_two (dirichletEnergy_nonneg hT.nonneg hπ_nn _)).trans
    (two_mul_dirichletEnergy_sqrt_le_genDirichletForm_log hT hπ_nn hstat hf)

/-- Factor-$2$ comparison for the genuine non-reversible generator Dirichlet form:
$\mathcal{E}^{\mathrm{gen}}_T(f, \log f) \le
2\,\mathcal{E}^{\mathrm{gen}}_{\widehat{T}}(f, \log f)$ (**Remark 3**). -/
theorem genDirichletForm_le_two_mul_additiveReversibilization_log {T : Matrix X X ℝ}
    (hT : IsStochasticMatrix T) {π : X → ℝ} (hπ : IsProbDist π) (hpos : ∀ x, 0 < π x)
    (hstat : IsStationaryMeasure T π) {f : X → ℝ} (hf : ∀ x, 0 < f x) :
    genDirichletForm T π f (fun x ↦ Real.log (f x)) ≤
      2 * genDirichletForm (additiveReversibilization T π) π f (fun x ↦ Real.log (f x)) := by
  have hrevhat := isReversibleMeasure_additiveReversibilization T hpos
  rw [genDirichletForm_eq_dirichletForm_of_reversible hrevhat,
    dirichletForm_additiveReversibilization T hpos]
  have hadj_nn : 0 ≤ -expectation π (fun x ↦ f x * generator T (fun y ↦ Real.log (f y)) x) := by
    have heq : -expectation π (fun x ↦ f x * generator T (fun y ↦ Real.log (f y)) x) =
        ∑ x : X, ∑ y : X, π x * T x y *
          (f x * (Real.log (f x) - Real.log (f y)) + f y - f x) := by
      have hlin := stationary_sum_eq hT hstat f
      have h1 : -expectation π (fun x ↦ f x * generator T (fun y ↦ Real.log (f y)) x) =
          ∑ x : X, ∑ y : X, π x * T x y * (f x * (Real.log (f x) - Real.log (f y))) := by
        simp only [expectation_apply, generator_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1]
      have hsplit : (∑ x : X, ∑ y : X, π x * T x y *
            (f x * (Real.log (f x) - Real.log (f y)) + f y - f x)) =
          (∑ x : X, ∑ y : X, π x * T x y * (f x * (Real.log (f x) - Real.log (f y)))) +
            ((∑ x : X, ∑ y : X, π x * T x y * f y) -
              (∑ x : X, ∑ y : X, π x * T x y * f x)) := by
        simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsplit, hlin, sub_self, add_zero]
    rw [heq]
    refine Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ ?_
    refine mul_nonneg (mul_nonneg (hπ.nonneg x) (hT.nonneg x y)) ?_
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hf y) (hf x))
    rw [Real.log_div (hf y).ne' (hf x).ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (hf x).le
    have hrhs : f x * (f y / f x - 1) = f y - f x := by field_simp [(hf x).ne']
    linarith
  have hsum : genDirichletForm T π f (fun x ↦ Real.log (f x)) +
      (-expectation π (fun x ↦ f x * generator T (fun y ↦ Real.log (f y)) x)) =
      2 * dirichletForm T π f (fun x ↦ Real.log (f x)) := by
    have hgen : genDirichletForm T π f (fun x ↦ Real.log (f x)) =
        ∑ x : X, ∑ y : X, π x * T x y * ((f x - f y) * Real.log (f x)) := by
      simp only [genDirichletForm_apply, generator_apply, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hadj : -expectation π (fun x ↦ f x * generator T (fun y ↦ Real.log (f y)) x) =
        ∑ x : X, ∑ y : X, π x * T x y * (f x * (Real.log (f x) - Real.log (f y))) := by
      simp only [expectation_apply, generator_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hdir : 2 * dirichletForm T π f (fun x ↦ Real.log (f x)) =
        ∑ x : X, ∑ y : X, π x * T x y *
          (f y * Real.log (f y) + f x * Real.log (f x) -
            f y * Real.log (f x) - f x * Real.log (f y)) := by
      simp only [dirichletForm_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hflog := stationary_sum_eq hT hstat (fun x ↦ f x * Real.log (f x))
    rw [hgen, hadj, hdir]
    have hlhs : (∑ x : X, ∑ y : X, π x * T x y * ((f x - f y) * Real.log (f x))) +
        (∑ x : X, ∑ y : X, π x * T x y * (f x * (Real.log (f x) - Real.log (f y)))) =
        (∑ x : X, ∑ y : X, π x * T x y * (f x * Real.log (f x))) +
          (∑ x : X, ∑ y : X, π x * T x y *
            (f x * Real.log (f x) - f y * Real.log (f x) - f x * Real.log (f y))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hrhs : (∑ x : X, ∑ y : X, π x * T x y *
          (f y * Real.log (f y) + f x * Real.log (f x) -
            f y * Real.log (f x) - f x * Real.log (f y))) =
        (∑ x : X, ∑ y : X, π x * T x y * (f y * Real.log (f y))) +
          (∑ x : X, ∑ y : X, π x * T x y *
            (f x * Real.log (f x) - f y * Real.log (f x) - f x * Real.log (f y))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hlhs, hrhs, hflog]
  linarith

private lemma isLeast_invModLogSobolevConst_of_stationary {T : Matrix X X ℝ}
    (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π)
    (hstat : IsStationaryMeasure T π) :
    IsLeast {c : ℝ | 0 ≤ c ∧ ∀ f : X → ℝ, (∀ x, 0 < f x) →
      entropy π f ≤ c * genDirichletForm T π f (fun x ↦ Real.log (f x))}
      (invModLogSobolevConst T π) := by
  have hpos := prob_pos_of_stationary hT hIrr hπ hstat
  have hThat := isStochasticMatrix_additiveReversibilization hT hπ hpos hstat
  have hIrrhat := isIrreducible_additiveReversibilization hT hIrr hπ hpos hstat
  have hrevhat := isReversibleMeasure_additiveReversibilization T hpos
  let S : Set ℝ := {c : ℝ | 0 ≤ c ∧ ∀ f : X → ℝ, (∀ x, 0 < f x) →
    entropy π f ≤ c * genDirichletForm T π f (fun x ↦ Real.log (f x))}
  have hne : S.Nonempty := by
    refine ⟨invLogSobolevConst (additiveReversibilization T π) π / 2,
      div_nonneg (invLogSobolevConst_nonneg hThat hIrrhat hπ hrevhat) (by norm_num), fun f hf ↦ ?_⟩
    have hlsi := entropy_le_invLogSobolevConst_mul hThat hIrrhat hπ hrevhat hf
    rw [dirichletEnergy_additiveReversibilization T hpos] at hlsi
    have h2 := two_mul_dirichletEnergy_sqrt_le_genDirichletForm_log hT hπ.nonneg hstat hf
    have ht_nn := invLogSobolevConst_nonneg hThat hIrrhat hπ hrevhat
    nlinarith
  have hclosed : IsClosed S := by
    have heq : S = Set.Ici 0 ∩ ⋂ (f : X → ℝ) (_ : ∀ x, 0 < f x),
        {c : ℝ | entropy π f ≤ c * genDirichletForm T π f (fun x ↦ Real.log (f x))} := by
      ext c; simp [S]
    rw [heq]
    exact isClosed_Ici.inter (isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (continuous_id.mul continuous_const))
  exact hclosed.isLeast_csInf hne ⟨0, fun _ h ↦ h.1⟩

/-- Factor-$2$ comparison
$\mathrm{t}_{\mathrm{MLS}}(\widehat{T}, \pi) \le 2 \mathrm{t}_{\mathrm{MLS}}(T, \pi)$
under additive reversibilization (**Remark 3**), using the genuine non-reversible
entropy-dissipation constant `invModLogSobolevConst T π` defined via
`genDirichletForm T π f (Real.log ∘ f)`. -/
theorem invModLogSobolevConst_additiveReversibilization_le {T : Matrix X X ℝ}
    (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π)
    (hstat : IsStationaryMeasure T π) :
    invModLogSobolevConst (additiveReversibilization T π) π ≤ 2 * invModLogSobolevConst T π := by
  have hpos := prob_pos_of_stationary hT hIrr hπ hstat
  have hleast := isLeast_invModLogSobolevConst_of_stationary hT hIrr hπ hstat
  have hmls_nn := hleast.1.1
  have hrevhat := isReversibleMeasure_additiveReversibilization T hpos
  refine (isLeast_invModLogSobolevConst
    (isStochasticMatrix_additiveReversibilization hT hπ hpos hstat)
    (isIrreducible_additiveReversibilization hT hIrr hπ hpos hstat)
    hπ hrevhat).2 ⟨by positivity, fun f hf ↦ ?_⟩
  calc entropy π f
      ≤ invModLogSobolevConst T π * genDirichletForm T π f (fun x ↦ Real.log (f x)) :=
        hleast.1.2 f hf
    _ ≤ invModLogSobolevConst T π *
          (2 * genDirichletForm (additiveReversibilization T π) π f (fun x ↦ Real.log (f x))) :=
        mul_le_mul_of_nonneg_left
          (genDirichletForm_le_two_mul_additiveReversibilization_log hT hπ hpos hstat hf) hmls_nn
    _ = (2 * invModLogSobolevConst T π) *
          dirichletForm (additiveReversibilization T π) π f (fun x ↦ Real.log (f x)) := by
        rw [genDirichletForm_eq_dirichletForm_of_reversible hrevhat]; ring

/-- **Remark 3 (Theorem 2 for non-reversible chains)**: for any irreducible row-stochastic $T$
with stationary distribution $\pi$ and $\widehat{d} \ge 2$,
$\mathrm{t}_{\mathrm{LS}}(T, \pi) \le 30 \mathrm{t}_{\mathrm{MLS}}(T, \pi) \log \widehat{d}$. -/
theorem invLogSobolevConst_le_thirty_mul_of_nonreversible {T : Matrix X X ℝ}
    (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π)
    (hstat : IsStationaryMeasure T π)
    (hdhat : 2 ≤ sparsityParam (additiveReversibilization T π)) :
    invLogSobolevConst T π ≤
      30 * invModLogSobolevConst T π *
        Real.log (sparsityParam (additiveReversibilization T π)) := by
  have hpos := prob_pos_of_stationary hT hIrr hπ hstat
  have hlog_nn : 0 ≤ Real.log (sparsityParam (additiveReversibilization T π)) :=
    Real.log_nonneg (by linarith)
  calc invLogSobolevConst T π
      = invLogSobolevConst (additiveReversibilization T π) π :=
        (invLogSobolevConst_additiveReversibilization T hpos).symm
    _ ≤ 15 * invModLogSobolevConst (additiveReversibilization T π) π *
          Real.log (sparsityParam (additiveReversibilization T π)) :=
        (invLogSobolevConst_bounds
          (isStochasticMatrix_additiveReversibilization hT hπ hpos hstat)
          (isIrreducible_additiveReversibilization hT hIrr hπ hpos hstat)
          hπ (isReversibleMeasure_additiveReversibilization T hpos) hdhat).2
    _ ≤ 15 * (2 * invModLogSobolevConst T π) *
          Real.log (sparsityParam (additiveReversibilization T π)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (invModLogSobolevConst_additiveReversibilization_le hT hIrr hπ hstat) (by norm_num))
          hlog_nn
    _ = 30 * invModLogSobolevConst T π *
          Real.log (sparsityParam (additiveReversibilization T π)) := by ring

/-- Unconditional version of Remark 3 (Theorem 2 for non-reversible chains) valid for all
irreducible row-stochastic chains via `max (sparsityParam (additiveReversibilization T π)) 2`. -/
theorem invLogSobolevConst_le_thirty_mul_of_nonreversible_max_two {T : Matrix X X ℝ}
    (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π)
    (hstat : IsStationaryMeasure T π) :
    invLogSobolevConst T π ≤
      30 * invModLogSobolevConst T π *
        Real.log (max (sparsityParam (additiveReversibilization T π)) 2) := by
  have hpos := prob_pos_of_stationary hT hIrr hπ hstat
  have hlog_nn : 0 ≤ Real.log (max (sparsityParam (additiveReversibilization T π)) 2) :=
    Real.log_nonneg (by linarith [le_max_right (sparsityParam (additiveReversibilization T π)) 2])
  calc invLogSobolevConst T π
      = invLogSobolevConst (additiveReversibilization T π) π :=
        (invLogSobolevConst_additiveReversibilization T hpos).symm
    _ ≤ 15 * invModLogSobolevConst (additiveReversibilization T π) π *
          Real.log (max (sparsityParam (additiveReversibilization T π)) 2) :=
        (invLogSobolevConst_bounds_max_two
          (isStochasticMatrix_additiveReversibilization hT hπ hpos hstat)
          (isIrreducible_additiveReversibilization hT hIrr hπ hpos hstat)
          hπ (isReversibleMeasure_additiveReversibilization T hpos)).2
    _ ≤ 15 * (2 * invModLogSobolevConst T π) *
          Real.log (max (sparsityParam (additiveReversibilization T π)) 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (invModLogSobolevConst_additiveReversibilization_le hT hIrr hπ hstat) (by norm_num))
          hlog_nn
    _ = 30 * invModLogSobolevConst T π *
          Real.log (max (sparsityParam (additiveReversibilization T π)) 2) := by ring

/-! #### Conjecture 1 and Peres–Tetali implication -/

/-- **Conjecture 1** (Section 1, eq. (12)): There exists a universal constant $c < \infty$ such
that for every finite irreducible reversible Markov chain with $d \ge 2$ and strictly positive
Ollivier–Ricci curvature $\tilde{\kappa} > 0$,
$\mathrm{t}_{\mathrm{LS}}(T, \pi) \le \frac{c \log d}{\tilde{\kappa}}$. -/
@[expose, nolint defsWithUnderscore]
def OllivierRicciLogSobolevConjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (T : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ),
    IsStochasticMatrix T → T.IsIrreducible → IsProbDist π → IsReversibleMeasure T π →
    2 ≤ sparsityParam T → 0 < ollivierRicciCurvature T →
    invLogSobolevConst T π ≤ c * Real.log (sparsityParam T) / ollivierRicciCurvature T
lemma ollivierRicciLogSobolevConjecture_def :
    OllivierRicciLogSobolevConjecture =
      (∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (T : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ),
        IsStochasticMatrix T → T.IsIrreducible → IsProbDist π → IsReversibleMeasure T π →
        2 ≤ sparsityParam T → 0 < ollivierRicciCurvature T →
        invLogSobolevConst T π ≤ c * Real.log (sparsityParam T) / ollivierRicciCurvature T) := rfl

/-- **Peres–Tetali implication** (Section 1, lines 163–168): Whenever a finite irreducible
reversible Markov chain with $d \ge 2$ satisfies a Peres–Tetali modified log-Sobolev estimate
$\mathrm{t}_{\mathrm{MLS}}(T, \pi) \le \frac{c_0}{\kappa}$, Theorem 2 yields
$\mathrm{t}_{\mathrm{LS}}(T, \pi) \le \frac{15 c_0 \log d}{\kappa}$. -/
theorem invLogSobolevConst_le_of_peresTetaliBound {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π)
    (hd : 2 ≤ sparsityParam T) {κ c₀ : ℝ}
    (hPT : invModLogSobolevConst T π ≤ c₀ / κ) :
    invLogSobolevConst T π ≤ 15 * c₀ * Real.log (sparsityParam T) / κ := by
  have hlog_nn : 0 ≤ Real.log (sparsityParam T) := Real.log_nonneg (by linarith)
  calc invLogSobolevConst T π
      ≤ 15 * invModLogSobolevConst T π * Real.log (sparsityParam T) :=
        (invLogSobolevConst_bounds hT hIrr hπ hrev hd).2
    _ ≤ 15 * (c₀ / κ) * Real.log (sparsityParam T) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPT (by norm_num)) hlog_nn
    _ = 15 * c₀ * Real.log (sparsityParam T) / κ := by ring

end FiniteReversibilization

end ReversibilizationAndConjecture

end Papers.arxiv_2503_02793

end
