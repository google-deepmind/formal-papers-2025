module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry D. Pfister, Oscar Sprumont, Gilles
   Zémor, "From Bit to Block: Decoding on Erasure Channels", arXiv:2501.05748 (v2),
   https://arxiv.org/abs/2501.05748. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_05748.Defs
public import PaperLib.InformationTheory.Coding.ReedMuller.GeneralizedHammingWeight
public import PaperLib.InformationTheory.Coding.CoveringRate
public import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Sum

/-!
# Reed–Muller Generalized Hamming Weight Bounds and Asymptotics

This module formalizes the binary Reed–Muller subcode support and dimension bounds, generalized
Hamming weight ratio lower bounds, and near-half-rate binomial dimension bounds from *From Bit to
Block: Decoding on Erasure Channels* (`arXiv:2501.05748v2`) over canonical `TauCeti` and
`PaperLib` carriers under standard Lean axioms:

* `wei_rm_prefix_subcode_optimal`: Wei's optimal prefix subcode theorem for binary Reed–Muller
  codes.
* `binEntropy_half_sub_div_two_le`, `one_sub_x_sq_le_binEntropy_half_sub`,
  `sum_choose_le_two_rpow_binEntropy`: quadratic binary-entropy bounds near `1 / 2` and the
  binary binomial tail bound via Hamming ball volumes.
* `rmbounds`: explicit support and dimension bounds for the prefix subcode `S_t` of `RM(n, d)`.
* `ratiorm`: asymptotic exponential lower bound on `d_r(RM(n, d)) / r` for `r ≤ 2 ^ (n - ε * n)`.
* `dim_reedMullerCode_ge_of_near_half` and `card_sub_dim_reedMullerCode_le`: near-half-rate
  asymptotic lower bound and non-asymptotic redundancy upper bound on `dim RM(n, d)`.
-/

public section

namespace Papers.arxiv_2501_05748

section WeiOptimalSubcode

/-- **Wei's optimal prefix subcode theorem**: for `t ≤ d ≤ n`, the prefix subcode `S_t` of
`RM(n, d)` has dimension `∑ k ∈ range (d - t + 1), (n - t).choose k`, consists of evaluations of
polynomials `p * ∏ j < t, X j` with `deg p ≤ d - t` not depending on the first `t` variables, has
support cardinality `2 ^ (n - t)`, and attains `d_{dim S_t}(RM(n, d)) = 2 ^ (n - t)`. -/
theorem wei_rm_prefix_subcode_optimal {n d t : ℕ} (htd : t ≤ d) (hdn : d ≤ n) :
    ReedMuller.reedMullerPrefixSubcode n d t ≤ TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n ∧
      Module.finrank (ZMod 2) (ReedMuller.reedMullerPrefixSubcode n d t) =
        ∑ k ∈ Finset.range (d - t + 1), (n - t).choose k ∧
      (∀ f : (Fin n → ZMod 2) → ZMod 2,
        f ∈ ReedMuller.reedMullerPrefixSubcode n d t ↔
          ∃ p : MvPolynomial (Fin n) (ZMod 2),
            p.totalDegree ≤ d - t ∧
            (∀ m ∈ p.support, ∀ j : Fin n, j.val < t → m j = 0) ∧
            f = TauCeti.evalFuncLinearMap (ZMod 2) n
              (p * ∏ i : Fin t, MvPolynomial.X (Fin.castLE (htd.trans hdn) i))) ∧
      (TauCeti.subcodeSupport (ReedMuller.reedMullerPrefixSubcode n d t)).ncard = 2 ^ (n - t) ∧
      TauCeti.generalizedHammingWeight (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n)
          (Module.finrank (ZMod 2) (ReedMuller.reedMullerPrefixSubcode n d t)) =
        (TauCeti.subcodeSupport (ReedMuller.reedMullerPrefixSubcode n d t)).ncard ∧
      TauCeti.generalizedHammingWeight (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n)
          (Module.finrank (ZMod 2) (ReedMuller.reedMullerPrefixSubcode n d t)) =
        2 ^ (n - t) := by
  have hprod :
      (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < t), MvPolynomial.X j :
          MvPolynomial (Fin n) (ZMod 2)) =
        ∏ i : Fin t, MvPolynomial.X (Fin.castLE (htd.trans hdn) i) := by
    symm
    refine Finset.prod_bij (fun i _ ↦ Fin.castLE (htd.trans hdn) i)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
      (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  refine ⟨ReedMuller.reedMullerPrefixSubcode_le_reedMullerCode n d t,
    ReedMuller.finrank_reedMullerPrefixSubcode htd, ?_,
    ReedMuller.ncard_subcodeSupport_reedMullerPrefixSubcode htd, ?_,
    ReedMuller.generalizedHammingWeight_reedMullerCode_finrank_prefixSubcode htd⟩
  · intro f
    rw [ReedMuller.mem_reedMullerPrefixSubcode_iff_exists_mvPolynomial htd, hprod]
  · rw [ReedMuller.generalizedHammingWeight_reedMullerCode_finrank_prefixSubcode htd,
      ReedMuller.ncard_subcodeSupport_reedMullerPrefixSubcode htd]

end WeiOptimalSubcode

section BinaryEntropyAndBinomialBounds

private lemma binEntropy_half_sub_eq {x : ℝ} (hx0 : -1 ≤ x) (hx1 : x ≤ 1) :
    Real.binEntropy ((1 - x) / 2) =
      Real.log 2 - ((1 - x) * Real.log (1 - x) + (1 + x) * Real.log (1 + x)) / 2 := by
  rcases eq_or_lt_of_le hx1 with rfl | hx1_lt
  · simp
    ring
  rcases eq_or_lt_of_le hx0 with rfl | hx0_lt
  · simp
    ring
  have h1mx : 0 < 1 - x := sub_pos.mpr hx1_lt
  have h1px : 0 < 1 + x := by linarith
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    show (1 : ℝ) - (1 - x) / 2 = (1 + x) / 2 by ring]
  simp only [Real.negMulLog_def]
  rw [Real.log_div h1mx.ne' two_ne_zero, Real.log_div h1px.ne' two_ne_zero]
  ring

/-- Quadratic upper bound on base-2 binary entropy around `1 / 2`: for `x ∈ [0, 1]`,
`binEntropy ((1 - x) / 2) / log 2 ≤ 1 - x ^ 2 / (2 * log 2)`. -/
theorem binEntropy_half_sub_div_two_le {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Real.binEntropy ((1 - x) / 2) / Real.log 2 ≤ 1 - x ^ 2 / (2 * Real.log 2) := by
  let f : ℝ → ℝ := fun t ↦ (1 - t) * Real.log (1 - t) + (1 + t) * Real.log (1 + t) - t ^ 2
  let f' : ℝ → ℝ := fun t ↦ Real.log (1 + t) - Real.log (1 - t) - 2 * t
  have hf'_cont : ContinuousOn f' (Set.Ico 0 1) := by
    intro t ht
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : 1 + t ≠ 0 := by linarith [ht.1]
    have h2 : 1 - t ≠ 0 := by linarith [ht.2]
    exact (((Real.continuousAt_log h1).comp (continuous_const.add continuous_id).continuousAt).sub
      ((Real.continuousAt_log h2).comp (continuous_const.sub continuous_id).continuousAt)).sub
      (continuous_const.mul continuous_id).continuousAt
  have hf'_hasDeriv : ∀ t ∈ interior (Set.Ico (0 : ℝ) 1),
      HasDerivAt f' (2 * t ^ 2 / (1 - t ^ 2)) t := by
    intro t ht
    rw [interior_Ico] at ht
    have h1 : 1 + t ≠ 0 := by linarith [ht.1]
    have h2 : 1 - t ≠ 0 := by linarith [ht.2]
    have h12 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have hd1 := (Real.hasDerivAt_log h1).comp t ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t))
    have hd2 := (Real.hasDerivAt_log h2).comp t ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
    have hd3 := (hasDerivAt_const t (2 : ℝ)).mul (hasDerivAt_id t)
    refine ((hd1.sub hd2).sub hd3).congr_deriv ?_
    field_simp [h1, h2, h12]
    ring
  have hf'_mono : MonotoneOn f' (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) hf'_cont ?_ ?_
    · intro t ht
      exact (hf'_hasDeriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hf'_hasDeriv t ht).deriv]
      rw [interior_Ico] at ht
      have hden : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      positivity
  have hf_cont : Continuous f := by
    have hc1 : Continuous fun t : ℝ ↦ (1 - t) * Real.log (1 - t) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    have hc2 : Continuous fun t : ℝ ↦ (1 + t) * Real.log (1 + t) :=
      Real.continuous_mul_log.comp (continuous_const.add continuous_id)
    exact (hc1.add hc2).sub (continuous_pow 2)
  have hf_hasDeriv : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), HasDerivAt f (f' t) t := by
    intro t ht
    rw [interior_Icc] at ht
    have h1 : 1 + t ≠ 0 := by linarith [ht.1]
    have h2 : 1 - t ≠ 0 := by linarith [ht.2]
    have hd1 := (Real.hasDerivAt_mul_log h2).comp t
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
    have hd2 := (Real.hasDerivAt_mul_log h1).comp t
      ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t))
    have hd3 := hasDerivAt_pow 2 t
    refine ((hd1.add hd2).sub hd3).congr_deriv ?_
    dsimp [f']
    ring
  have hf_mono : MonotoneOn f (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hf_cont.continuousOn ?_ ?_
    · intro t ht
      exact (hf_hasDeriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hf_hasDeriv t ht).deriv]
      rw [interior_Icc] at ht
      have hf'0 : f' 0 = 0 := by simp [f']
      rw [← hf'0]
      exact hf'_mono ⟨le_rfl, zero_lt_one⟩ ⟨ht.1.le, ht.2⟩ ht.1.le
  have hf0 : f 0 = 0 := by simp [f]
  have hfx : 0 ≤ f x := by
    rw [← hf0]
    exact hf_mono ⟨le_rfl, zero_le_one⟩ hx hx.1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [binEntropy_half_sub_eq (by linarith [hx.1]) hx.2]
  rw [div_le_iff₀ hlog2]
  have hsum_ge : x ^ 2 ≤ (1 - x) * Real.log (1 - x) + (1 + x) * Real.log (1 + x) := by
    dsimp [f] at hfx
    linarith
  have hcancel : (1 - x ^ 2 / (2 * Real.log 2)) * Real.log 2 = Real.log 2 - x ^ 2 / 2 := by
    field_simp [hlog2.ne']
  rw [hcancel]
  linarith

/-- Quadratic lower bound on base-2 binary entropy on `[0, 1 / 2]`: for `x ∈ [0, 1 / 2]`,
`1 - x ^ 2 ≤ binEntropy ((1 - x) / 2) / log 2`. -/
theorem one_sub_x_sq_le_binEntropy_half_sub {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    1 - x ^ 2 ≤ Real.binEntropy ((1 - x) / 2) / Real.log 2 := by
  let g : ℝ → ℝ :=
    fun t ↦ 2 * Real.log 2 * t ^ 2 - (1 - t) * Real.log (1 - t) - (1 + t) * Real.log (1 + t)
  let g' : ℝ → ℝ := fun t ↦ 4 * Real.log 2 * t - Real.log (1 + t) + Real.log (1 - t)
  have hg'_cont : ContinuousOn g' (Set.Icc 0 (1 / 2)) := by
    intro t ht
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : 1 + t ≠ 0 := by linarith [ht.1]
    have h2 : 1 - t ≠ 0 := by linarith [ht.2]
    exact ((continuous_const.mul continuous_id).continuousAt.sub
      ((Real.continuousAt_log h1).comp (continuous_const.add continuous_id).continuousAt)).add
      ((Real.continuousAt_log h2).comp (continuous_const.sub continuous_id).continuousAt)
  have hg'_hasDeriv : ∀ t ∈ interior (Set.Icc (0 : ℝ) (1 / 2)),
      HasDerivAt g' (4 * Real.log 2 - 2 / (1 - t ^ 2)) t := by
    intro t ht
    rw [interior_Icc] at ht
    have h1 : 1 + t ≠ 0 := by linarith [ht.1]
    have h2 : 1 - t ≠ 0 := by linarith [ht.2]
    have h12 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have hd0 := (hasDerivAt_const t (4 * Real.log 2)).mul (hasDerivAt_id t)
    have hd1 := (Real.hasDerivAt_log h1).comp t ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t))
    have hd2 := (Real.hasDerivAt_log h2).comp t ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
    refine ((hd0.sub hd1).add hd2).congr_deriv ?_
    field_simp [h1, h2, h12]
    ring
  have hg'_mono : MonotoneOn g' (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hg'_cont ?_ ?_
    · intro t ht
      exact (hg'_hasDeriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hg'_hasDeriv t ht).deriv]
      rw [interior_Icc] at ht
      have hden : (3 / 4 : ℝ) ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hfrac : 2 / (1 - t ^ 2) ≤ 8 / 3 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      have hlog : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      linarith
  have hg_cont : Continuous g := by
    have hc1 : Continuous fun t : ℝ ↦ (1 - t) * Real.log (1 - t) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    have hc2 : Continuous fun t : ℝ ↦ (1 + t) * Real.log (1 + t) :=
      Real.continuous_mul_log.comp (continuous_const.add continuous_id)
    exact (((continuous_const.mul (continuous_pow 2)).sub hc1).sub hc2)
  have hg_hasDeriv : ∀ t ∈ interior (Set.Icc (0 : ℝ) (1 / 2)), HasDerivAt g (g' t) t := by
    intro t ht
    rw [interior_Icc] at ht
    have h1 : 1 + t ≠ 0 := by linarith [ht.1]
    have h2 : 1 - t ≠ 0 := by linarith [ht.2]
    have hd0 := (hasDerivAt_const t (2 * Real.log 2)).mul (hasDerivAt_pow 2 t)
    have hd1 := (Real.hasDerivAt_mul_log h2).comp t
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
    have hd2 := (Real.hasDerivAt_mul_log h1).comp t
      ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t))
    refine ((hd0.sub hd1).sub hd2).congr_deriv ?_
    dsimp [g']
    ring
  have hg_mono : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hg_cont.continuousOn ?_ ?_
    · intro t ht
      exact (hg_hasDeriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hg_hasDeriv t ht).deriv]
      rw [interior_Icc] at ht
      have hg'0 : g' 0 = 0 := by simp [g']
      rw [← hg'0]
      exact hg'_mono ⟨le_rfl, by norm_num⟩ ⟨ht.1.le, ht.2.le⟩ ht.1.le
  have hg0 : g 0 = 0 := by simp [g]
  have hgx : 0 ≤ g x := by
    rw [← hg0]
    exact hg_mono ⟨le_rfl, by norm_num⟩ hx hx.1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [binEntropy_half_sub_eq (by linarith [hx.1]) (by linarith [hx.2])]
  rw [le_div_iff₀ hlog2]
  dsimp [g] at hgx
  linarith

/-- Binary binomial tail bound via Hamming ball volumes: for `1 ≤ m` and `s / m ≤ 1 / 2`,
`∑ k ∈ range (s + 1), m.choose k ≤ 2 ^ (binEntropy (s / m) / log 2 * m)`. -/
theorem sum_choose_le_two_rpow_binEntropy {m s : ℕ} (hm : 1 ≤ m)
    (hs : (s : ℝ) / m ≤ 1 / 2) :
    ((∑ k ∈ Finset.range (s + 1), m.choose k : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (Real.binEntropy ((s : ℝ) / m) / Real.log 2 * m) := by
  have hball := TauCeti.hammingBallVolume_le_rpow_qaryEntropyBase (q := 2) (n := m) (r := s)
    (by decide) hm (by norm_num; exact hs)
  have hvol : TauCeti.hammingBallVolume 2 m s = ∑ k ∈ Finset.range (s + 1), m.choose k := by
    rw [TauCeti.hammingBallVolume_def]
    simp
  have hent :
      Real.qaryEntropyBase 2 ((s : ℝ) / m) = Real.binEntropy ((s : ℝ) / m) / Real.log 2 := by
    rw [Real.qaryEntropyBase_def, Real.qaryEntropy_two, Nat.cast_ofNat]
  rw [hvol, hent] at hball
  simpa [mul_comm] using hball

end BinaryEntropyAndBinomialBounds

section ReedMullerBoundsAndRatio

private lemma logb_two_div_tendsto_zero :
    Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 : ℝ)) Filter.atTop (nhds 0) := by
    simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hreal : Filter.Tendsto (fun x : ℝ ↦ Real.logb 2 x / x) Filter.atTop (nhds 0) := by
    have hdiv := hlog.div_const (Real.log 2)
    rw [zero_div] at hdiv
    refine hdiv.congr fun x ↦ ?_
    rw [Real.logb, Real.rpow_one, div_div, mul_comm (x : ℝ) (Real.log 2), ← div_div]
  exact hreal.comp tendsto_natCast_atTop_atTop

private lemma logb_two_tendsto_atTop :
    Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) Filter.atTop Filter.atTop := by
  have hlog : Filter.Tendsto (fun x : ℝ ↦ Real.log x) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop
  have hdiv := hlog.atTop_div_const (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  exact hdiv.comp tendsto_natCast_atTop_atTop

private lemma mul_logb_two_tendsto_atTop :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.logb 2 (n : ℝ)) Filter.atTop Filter.atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ logb_two_tendsto_atTop

private lemma sqrt_div_mul_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    Real.sqrt (a / b) * b = Real.sqrt (b * a) := by
  nth_rw 2 [← Real.sqrt_sq hb.le]
  rw [← Real.sqrt_mul (div_nonneg ha hb.le)]
  congr 1
  field_simp [hb.ne']

private lemma sqrt_mul_div_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    Real.sqrt (b * a) / b = Real.sqrt (a / b) := by
  rw [← sqrt_div_mul_eq ha hb, mul_div_cancel_right₀ _ hb.ne']

/-- **Reed–Muller prefix subcode support and dimension bounds**: for `1 ≤ n`,
`d ≤ n / 2 + sqrt (n * log₂ n)`, and `5 * sqrt (n * log₂ n) ≤ t ≤ d`, the canonical prefix
subcode `S_t` of `RM(n, d)` satisfies `2 ^ (n - t) ≤ |supp(S_t)|` and
`dim S_t ≤ 2 ^ (n - t) * 2 ^ (-(1 / 4) * (t ^ 2 / n - t ^ 3 / n ^ 2))`. -/
theorem rmbounds {n d t : ℕ} (hn : 1 ≤ n)
    (hd : (d : ℝ) ≤ (n : ℝ) / 2 + Real.sqrt ((n : ℝ) * Real.logb 2 n))
    (ht_lo : 5 * Real.sqrt ((n : ℝ) * Real.logb 2 n) ≤ t)
    (ht_hi : t ≤ d) :
    2 ^ (n - t) ≤ (TauCeti.subcodeSupport (ReedMuller.reedMullerPrefixSubcode n d t)).ncard ∧
      (Module.finrank (ZMod 2) (ReedMuller.reedMullerPrefixSubcode n d t) : ℝ) ≤
        (2 : ℝ) ^ ((n - t : ℕ) : ℝ) *
          (2 : ℝ) ^ (-(1 / 4 : ℝ) * ((t : ℝ) ^ 2 / n - (t : ℝ) ^ 3 / (n : ℝ) ^ 2)) := by
  refine ⟨le_of_eq (ReedMuller.ncard_subcodeSupport_reedMullerPrefixSubcode ht_hi).symm, ?_⟩
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsqrt_nonneg : 0 ≤ Real.sqrt ((n : ℝ) * Real.logb 2 n) := Real.sqrt_nonneg _
  have ht_le_d : (t : ℝ) ≤ d := by exact_mod_cast ht_hi
  have hsqrt_le_n : Real.sqrt ((n : ℝ) * Real.logb 2 n) ≤ (n : ℝ) / 8 := by linarith
  have ht_lt_n_real : (t : ℝ) < n := by linarith
  have ht_lt_n : t < n := by exact_mod_cast ht_lt_n_real
  have hm_ge : 1 ≤ n - t := by omega
  have hm_pos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by positivity
  have hm_cast : ((n - t : ℕ) : ℝ) = (n : ℝ) - t := by
    rw [Nat.cast_sub ht_lt_n.le]
  have hs_cast : ((d - t : ℕ) : ℝ) = (d : ℝ) - t := by
    rw [Nat.cast_sub ht_hi]
  have hs_le_real : ((d - t : ℕ) : ℝ) ≤ (n : ℝ) / 2 - 4 * (t : ℝ) / 5 := by
    linarith
  let x : ℝ := 3 * (t : ℝ) / (5 * n)
  have hx_nonneg : 0 ≤ x := by positivity
  have hx_le_one : x ≤ 1 := by
    dsimp [x]
    rw [div_le_one (by positivity)]
    linarith
  have hs_div_le : ((d - t : ℕ) : ℝ) / ((n - t : ℕ) : ℝ) ≤ (1 - x) / 2 := by
    rw [hm_cast]
    have h1 : ((d - t : ℕ) : ℝ) / ((n : ℝ) - t) ≤
        ((n : ℝ) / 2 - 4 * (t : ℝ) / 5) / ((n : ℝ) - t) :=
      div_le_div_of_nonneg_right hs_le_real (by linarith)
    refine h1.trans ?_
    rw [div_le_div_iff₀ (by linarith) two_pos]
    dsimp [x]
    have hmul : ((n : ℝ) / 2 - 4 * (t : ℝ) / 5) * 2 = (n : ℝ) - 8 * (t : ℝ) / 5 := by ring
    have hrhs : (1 - 3 * (t : ℝ) / (5 * n)) * ((n : ℝ) - t) =
        (n : ℝ) - 8 * (t : ℝ) / 5 + 3 * (t : ℝ) ^ 2 / (5 * n) := by
      field_simp [hn_pos.ne']
      ring
    have hsq : 0 ≤ 3 * (t : ℝ) ^ 2 / (5 * n) := by positivity
    linarith
  have hs_div_half : ((d - t : ℕ) : ℝ) / ((n - t : ℕ) : ℝ) ≤ 1 / 2 := by
    refine hs_div_le.trans ?_
    linarith
  have hdim_eq :
      (Module.finrank (ZMod 2) (ReedMuller.reedMullerPrefixSubcode n d t) : ℝ) =
        ((∑ k ∈ Finset.range (d - t + 1), (n - t).choose k : ℕ) : ℝ) := by
    exact_mod_cast ReedMuller.finrank_reedMullerPrefixSubcode ht_hi
  rw [hdim_eq]
  refine (sum_choose_le_two_rpow_binEntropy hm_ge hs_div_half).trans ?_
  have hent_mono :
      Real.binEntropy (((d - t : ℕ) : ℝ) / ((n - t : ℕ) : ℝ)) ≤
        Real.binEntropy ((1 - x) / 2) := by
    rcases eq_or_lt_of_le hs_div_le with heq | hlt
    · rw [heq]
    · have hs_inv : ((d - t : ℕ) : ℝ) / ((n - t : ℕ) : ℝ) ≤ 2⁻¹ := by
        norm_num
        exact hs_div_half
      exact (Real.binEntropy_strictMonoOn
        ⟨by positivity, hs_inv⟩ ⟨by linarith, by linarith⟩ hlt).le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hconst_le : (1 / 4 : ℝ) * ((t : ℝ) / n) ^ 2 ≤ x ^ 2 / (2 * Real.log 2) := by
    have hsq_eq : x ^ 2 / (2 * Real.log 2) = 9 / (50 * Real.log 2) * ((t : ℝ) / n) ^ 2 := by
      dsimp [x]
      ring
    rw [hsq_eq]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hexp_le :
      Real.binEntropy (((d - t : ℕ) : ℝ) / ((n - t : ℕ) : ℝ)) / Real.log 2 * ((n - t : ℕ) : ℝ) ≤
        ((n - t : ℕ) : ℝ) + (-(1 / 4 : ℝ) * ((t : ℝ) ^ 2 / n - (t : ℝ) ^ 3 / (n : ℝ) ^ 2)) := by
    have h1 : Real.binEntropy (((d - t : ℕ) : ℝ) / ((n - t : ℕ) : ℝ)) / Real.log 2 ≤
        Real.binEntropy ((1 - x) / 2) / Real.log 2 :=
      div_le_div_of_nonneg_right hent_mono hlog2_pos.le
    have h2 : Real.binEntropy ((1 - x) / 2) / Real.log 2 ≤ 1 - x ^ 2 / (2 * Real.log 2) :=
      binEntropy_half_sub_div_two_le ⟨hx_nonneg, hx_le_one⟩
    have h3 : 1 - x ^ 2 / (2 * Real.log 2) ≤ 1 - (1 / 4 : ℝ) * ((t : ℝ) / n) ^ 2 := by
      linarith
    have hmul := mul_le_mul_of_nonneg_right (h1.trans (h2.trans h3)) hm_pos.le
    refine hmul.trans_eq ?_
    rw [hm_cast]
    field_simp [hn_pos.ne']
    ring
  calc (2 : ℝ) ^ (Real.binEntropy (((d - t : ℕ) : ℝ) / ((n - t : ℕ) : ℝ)) / Real.log 2 *
        ((n - t : ℕ) : ℝ))
      ≤ (2 : ℝ) ^ (((n - t : ℕ) : ℝ) +
          (-(1 / 4 : ℝ) * ((t : ℝ) ^ 2 / n - (t : ℝ) ^ 3 / (n : ℝ) ^ 2))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    _ = (2 : ℝ) ^ ((n - t : ℕ) : ℝ) *
          (2 : ℝ) ^ (-(1 / 4 : ℝ) * ((t : ℝ) ^ 2 / n - (t : ℝ) ^ 3 / (n : ℝ) ^ 2)) :=
        Real.rpow_add two_pos _ _

private lemma sq_mul_one_sub_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 / 3) :
    a ^ 2 * (1 - a) ≤ b ^ 2 * (1 - b) := by
  have h1 : 0 ≤ b - a := sub_nonneg.mpr hab
  have h2 : 0 ≤ 2 - 2 * b - a := by linarith
  have h3 : 0 ≤ 2 - 2 * a - b := by linarith
  have hid : 2 * (b ^ 2 * (1 - b) - a ^ 2 * (1 - a)) =
      (b - a) * (b * (2 - 2 * b - a) + a * (2 - 2 * a - b)) := by ring
  have hnonneg : 0 ≤ (b - a) * (b * (2 - 2 * b - a) + a * (2 - 2 * a - b)) :=
    mul_nonneg h1 (add_nonneg (mul_nonneg (ha.trans hab) h2) (mul_nonneg ha h3))
  linarith

/-- **Reed–Muller generalized Hamming weight ratio lower bound**: for all sufficiently large `n`,
every `d ≤ n / 2 + sqrt (n * log₂ n)`, every `ε ∈ [6 * sqrt (log₂ n / n), 1 / 2]`, and every
`1 ≤ r ≤ dim RM(n, d)` with `r ≤ 2 ^ (n - ε * n)`, we have
`2 ^ (ε ^ 2 * n / 10) ≤ d_r(RM(n, d)) / r`. -/
theorem ratiorm :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ d : ℕ,
      (d : ℝ) ≤ (n : ℝ) / 2 + Real.sqrt ((n : ℝ) * Real.logb 2 n) →
      ∀ ε : ℝ, 6 * Real.sqrt (Real.logb 2 n / n) ≤ ε → ε ≤ 1 / 2 →
      ∀ r : ℕ, 1 ≤ r →
        r ≤ Module.finrank (ZMod 2) (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n) →
        (r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - ε * n) →
        (2 : ℝ) ^ (ε ^ 2 * n / 10) ≤
          (TauCeti.generalizedHammingWeight (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n) r : ℝ) /
            r := by
  have h1 : ∀ᶠ n : ℕ in Filter.atTop, 100 ≤ n := Filter.eventually_ge_atTop 100
  have h2 : ∀ᶠ n : ℕ in Filter.atTop, 10 ≤ Real.logb 2 (n : ℝ) :=
    logb_two_tendsto_atTop.eventually (Filter.eventually_ge_atTop 10)
  have h3 : ∀ᶠ n : ℕ in Filter.atTop,
      100 ≤ 6 * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)) := by
    have hbig : ∀ᶠ n : ℕ in Filter.atTop, (300 : ℝ) ≤ (n : ℝ) * Real.logb 2 (n : ℝ) :=
      mul_logb_two_tendsto_atTop.eventually (Filter.eventually_ge_atTop 300)
    filter_upwards [hbig] with n hn
    have hsq : (50 / 3 : ℝ) ^ 2 ≤ (n : ℝ) * Real.logb 2 (n : ℝ) := by linarith
    have hsqrt : (50 / 3 : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)) :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 50 / 3)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    linarith
  have h4 : ∀ᶠ n : ℕ in Filter.atTop, Real.logb 2 (n : ℝ) / (n : ℝ) ≤ 1 / 36 :=
    logb_two_div_tendsto_zero.eventually (Iic_mem_nhds (by norm_num))
  filter_upwards [h1, h2, h3, h4] with n hn100 hlog10 hsqrt100 hratio d hd ε hε_lo hε_hi r hr1
      hr_dim hr_up
  have hn_pos : (0 : ℝ) < n := by positivity
  have hr_pos : (0 : ℝ) < r := by positivity
  have hsqrt_div_le : Real.sqrt (Real.logb 2 (n : ℝ) / n) ≤ 1 / 6 := by
    have hsq : (1 / 6 : ℝ) ^ 2 = 1 / 36 := by norm_num
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 6), hsq]
    exact Real.sqrt_le_sqrt hratio
  have hsqrt_mul_le : Real.sqrt ((n : ℝ) * Real.logb 2 n) ≤ (n : ℝ) / 6 := by
    have h2 : Real.sqrt (Real.logb 2 (n : ℝ) / n) * n =
        Real.sqrt ((n : ℝ) * Real.logb 2 n) :=
      sqrt_div_mul_eq (by linarith) hn_pos
    nlinarith [hsqrt_div_le, hn_pos, h2]
  have hd_le_twothirds : (d : ℝ) ≤ 2 * (n : ℝ) / 3 := by linarith only [hd, hsqrt_mul_le]
  have hdn : d ≤ n := by
    have : (d : ℝ) ≤ n := by linarith only [hd_le_twothirds, hn_pos]
    exact_mod_cast this
  have hε_pos : 0 < ε := by
    have hpos_log : 0 < Real.logb 2 (n : ℝ) / n := div_pos (by linarith) hn_pos
    have hpos_sq : 0 < Real.sqrt (Real.logb 2 n / n) := Real.sqrt_pos.mpr hpos_log
    linarith only [hε_lo, hpos_sq]
  by_cases hcase : (r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - d - ε ^ 2 * n / 10)
  · have hne : TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n ≠ ⊥ := by
      intro hbot
      rw [hbot] at hr_dim
      simp at hr_dim
      omega
    have hd1 : TauCeti.generalizedHammingWeight (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n) 1 =
        2 ^ (n - d) := by
      rw [TauCeti.generalizedHammingWeight_one_eq_hammingMinDist hne,
        TauCeti.hammingMinDist_reedMullerCode_zmod_two hdn]
    have hdr_ge : 2 ^ (n - d) ≤
        TauCeti.generalizedHammingWeight (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n) r := by
      rw [← hd1]
      rcases eq_or_lt_of_le hr1 with rfl | h1r
      · exact le_rfl
      · exact (TauCeti.generalizedHammingWeight_strictMonoOn _ h1r hr_dim).le
    have hdr_real : (2 : ℝ) ^ ((n : ℝ) - d) ≤
        (TauCeti.generalizedHammingWeight (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n) r : ℝ) := by
      have hcast : ((2 ^ (n - d) : ℕ) : ℝ) ≤
          (TauCeti.generalizedHammingWeight (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n) r : ℝ) := by
        exact_mod_cast hdr_ge
      refine hcast.trans_eq' ?_
      push_cast
      rw [← Real.rpow_natCast (2 : ℝ) (n - d), Nat.cast_sub hdn]
    rw [le_div_iff₀ hr_pos]
    calc (2 : ℝ) ^ (ε ^ 2 * n / 10) * (r : ℝ)
        ≤ (2 : ℝ) ^ (ε ^ 2 * n / 10) * (2 : ℝ) ^ ((n : ℝ) - d - ε ^ 2 * n / 10) :=
          mul_le_mul_of_nonneg_left hcase (by positivity)
      _ = (2 : ℝ) ^ (ε ^ 2 * n / 10 + ((n : ℝ) - d - ε ^ 2 * n / 10)) :=
          (Real.rpow_add two_pos _ _).symm
      _ = (2 : ℝ) ^ ((n : ℝ) - d) := by ring_nf
      _ ≤ (TauCeti.generalizedHammingWeight (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n) r : ℝ) :=
          hdr_real
  · push Not at hcase
    have hlogr_gt : (n : ℝ) - d - ε ^ 2 * n / 10 < Real.logb 2 (r : ℝ) := by
      have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hcase
      rwa [Real.logb_rpow two_pos (by norm_num)] at h
    have hlogr_le : Real.logb 2 (r : ℝ) ≤ (n : ℝ) - ε * n := by
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hr_pos hr_up
      rwa [Real.logb_rpow two_pos (by norm_num)] at h
    let arg : ℝ := (n : ℝ) - ε ^ 2 * n / 10 - Real.logb 2 (r : ℝ)
    have harg_ge : ε * n - ε ^ 2 * n / 10 ≤ arg := by
      dsimp [arg]
      linarith only [hlogr_le]
    have harg_nonneg : 0 ≤ arg := by
      have h19 : (0 : ℝ) ≤ ε * n * (1 - ε / 10) :=
        mul_nonneg (mul_nonneg hε_pos.le hn_pos.le) (by linarith only [hε_hi])
      linarith only [harg_ge, h19]
    let t : ℕ := Nat.floor arg
    have ht_le_arg : (t : ℝ) ≤ arg := Nat.floor_le harg_nonneg
    have harg_lt_t1 : arg < (t : ℝ) + 1 := Nat.lt_floor_add_one arg
    have ht_lt_d_real : (t : ℝ) < d := by
      have harg_lt_d : arg < d := by
        dsimp [arg]
        linarith only [hlogr_gt]
      exact ht_le_arg.trans_lt harg_lt_d
    have ht_lt_d : t < d := by exact_mod_cast ht_lt_d_real
    have htd : t ≤ d := ht_lt_d.le
    have htn : t ≤ n := htd.trans hdn
    have hεn_ge : 6 * Real.sqrt ((n : ℝ) * Real.logb 2 n) ≤ ε * n := by
      have heq : Real.sqrt (Real.logb 2 (n : ℝ) / n) * n =
          Real.sqrt ((n : ℝ) * Real.logb 2 n) :=
        sqrt_div_mul_eq (by linarith) hn_pos
      have hmul := mul_le_mul_of_nonneg_right hε_lo hn_pos.le
      linarith only [hmul, heq]
    have ht_ge_5sqrt : 5 * Real.sqrt ((n : ℝ) * Real.logb 2 n) ≤ t := by
      have h1920 : (19 / 20 : ℝ) * (ε * n) ≤ ε * n - ε ^ 2 * n / 10 := by
        nlinarith [hε_pos, hε_hi, hn_pos]
      linarith only [harg_lt_t1, harg_ge, h1920, hεn_ge, hsqrt100]
    have hrm := rmbounds (by omega) hd ht_ge_5sqrt htd
    let x₀ : ℝ := ε - ε ^ 2 / 10 - 1 / n
    have hx₀_ge : (47 / 50 : ℝ) * ε ≤ x₀ := by
      have h_inv_le : (1 : ℝ) / n ≤ ε / 100 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num)]
        linarith only [hεn_ge, hsqrt100]
      have h_sq_le : ε ^ 2 / 10 ≤ ε / 20 := by nlinarith [hε_pos, hε_hi]
      dsimp [x₀]
      linarith only [h_inv_le, h_sq_le]
    have hx₀_nonneg : 0 ≤ x₀ := (mul_nonneg (by norm_num) hε_pos.le).trans hx₀_ge
    have hx₀_le_tdiv : x₀ ≤ (t : ℝ) / n := by
      rw [le_div_iff₀ hn_pos]
      have hmul : x₀ * n = ε * n - ε ^ 2 * n / 10 - 1 := by
        dsimp [x₀]
        field_simp [hn_pos.ne']
      linarith only [hmul, harg_lt_t1, harg_ge]
    have htdiv_le : (t : ℝ) / n ≤ 2 / 3 := by
      rw [div_le_iff₀ hn_pos]
      have ht_le_d : (t : ℝ) ≤ d := by exact_mod_cast htd
      linarith only [ht_le_d, hd_le_twothirds]
    have h1mx₀ : 1 / 2 ≤ 1 - x₀ := by
      have hx₀_lt : x₀ < ε := by
        dsimp [x₀]
        have hpos1 : 0 < ε ^ 2 / 10 + 1 / n := by positivity
        linarith only [hpos1]
      linarith only [hx₀_lt, hε_hi]
    have hpoly_ge : (2209 / 20000 : ℝ) * (ε ^ 2 * n) ≤
        (1 / 4 : ℝ) * ((t : ℝ) ^ 2 / n - (t : ℝ) ^ 3 / (n : ℝ) ^ 2) := by
      have hmono := sq_mul_one_sub_mono hx₀_nonneg hx₀_le_tdiv htdiv_le
      have hsq : (2209 / 2500 : ℝ) * ε ^ 2 ≤ x₀ ^ 2 := by
        calc (2209 / 2500 : ℝ) * ε ^ 2 = ((47 / 50 : ℝ) * ε) ^ 2 := by ring
          _ ≤ x₀ ^ 2 := pow_le_pow_left₀ (by positivity) hx₀_ge 2
      have hlower : (2209 / 2500 : ℝ) * ε ^ 2 * (1 / 2) ≤ x₀ ^ 2 * (1 - x₀) :=
        mul_le_mul hsq h1mx₀ (by norm_num) (sq_nonneg x₀)
      calc (2209 / 20000 : ℝ) * (ε ^ 2 * n)
          = (n : ℝ) / 4 * ((2209 / 2500 : ℝ) * ε ^ 2 * (1 / 2)) := by ring
        _ ≤ (n : ℝ) / 4 * (x₀ ^ 2 * (1 - x₀)) :=
            mul_le_mul_of_nonneg_left hlower (by positivity)
        _ ≤ (n : ℝ) / 4 * (((t : ℝ) / n) ^ 2 * (1 - (t : ℝ) / n)) :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
        _ = (1 / 4 : ℝ) * ((t : ℝ) ^ 2 / n - (t : ℝ) ^ 3 / (n : ℝ) ^ 2) := by
            field_simp [hn_pos.ne']
    have hexp_bound : ε ^ 2 * n / 10 + 1 ≤
        (1 / 4 : ℝ) * ((t : ℝ) ^ 2 / n - (t : ℝ) ^ 3 / (n : ℝ) ^ 2) := by
      have hε2n : 360 ≤ ε ^ 2 * n := by
        have hsq1 : (6 * Real.sqrt (Real.logb 2 (n : ℝ) / n)) ^ 2 ≤ ε ^ 2 :=
          pow_le_pow_left₀ (by positivity) hε_lo 2
        have hsq2 : (6 * Real.sqrt (Real.logb 2 (n : ℝ) / n)) ^ 2 =
            36 * (Real.logb 2 n / n) := by
          rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hn_pos.le)]
          norm_num
        rw [hsq2] at hsq1
        have hmul := mul_le_mul_of_nonneg_right hsq1 hn_pos.le
        have h36 : 36 * (Real.logb 2 (n : ℝ) / n) * n = 36 * Real.logb 2 n := by
          field_simp [hn_pos.ne']
        linarith only [hmul, h36, hlog10]
      linarith only [hε2n, hpoly_ge]
    have hdim_le_r_real :
        (Module.finrank (ZMod 2) (ReedMuller.reedMullerPrefixSubcode n d t) : ℝ) ≤ (r : ℝ) := by
      have hr_gt : (2 : ℝ) ^ ((n : ℝ) - t - 1 - ε ^ 2 * n / 10) < (r : ℝ) := by
        have hexp_lt : (n : ℝ) - t - 1 - ε ^ 2 * n / 10 < Real.logb 2 (r : ℝ) := by
          dsimp [arg] at harg_lt_t1
          linarith only [harg_lt_t1]
        have hr_eq : (2 : ℝ) ^ Real.logb 2 (r : ℝ) = (r : ℝ) :=
          Real.rpow_logb two_pos (by norm_num) hr_pos
        rw [← hr_eq]
        exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp_lt
      refine hrm.2.trans ?_
      have hpow_le : (2 : ℝ) ^ ((n - t : ℕ) : ℝ) *
            (2 : ℝ) ^ (-(1 / 4 : ℝ) * ((t : ℝ) ^ 2 / n - (t : ℝ) ^ 3 / (n : ℝ) ^ 2)) ≤
          (2 : ℝ) ^ ((n : ℝ) - t - 1 - ε ^ 2 * n / 10) := by
        rw [← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        rw [Nat.cast_sub htn]
        linarith only [hexp_bound]
      exact hpow_le.trans hr_gt.le
    have hdim_le_r :
        Module.finrank (ZMod 2) (ReedMuller.reedMullerPrefixSubcode n d t) ≤ r := by
      exact_mod_cast hdim_le_r_real
    have hdr_ge :=
      ReedMuller.pow_le_generalizedHammingWeight_reedMullerCode_of_finrank_le htd hdim_le_r hr_dim
    have hdr_real : (2 : ℝ) ^ ((n : ℝ) - t) ≤
        (TauCeti.generalizedHammingWeight (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n) r : ℝ) := by
      have hcast : ((2 ^ (n - t) : ℕ) : ℝ) ≤
          (TauCeti.generalizedHammingWeight (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n) r : ℝ) := by
        exact_mod_cast hdr_ge
      refine hcast.trans_eq' ?_
      push_cast
      rw [← Real.rpow_natCast (2 : ℝ) (n - t), Nat.cast_sub htn]
    have hr_le_pow : (r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - t - ε ^ 2 * n / 10) := by
      have hr_eq : (2 : ℝ) ^ Real.logb 2 (r : ℝ) = (r : ℝ) :=
        Real.rpow_logb two_pos (by norm_num) hr_pos
      rw [← hr_eq]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      dsimp [arg] at ht_le_arg
      linarith only [ht_le_arg]
    rw [le_div_iff₀ hr_pos]
    calc (2 : ℝ) ^ (ε ^ 2 * n / 10) * (r : ℝ)
        ≤ (2 : ℝ) ^ (ε ^ 2 * n / 10) * (2 : ℝ) ^ ((n : ℝ) - t - ε ^ 2 * n / 10) :=
          mul_le_mul_of_nonneg_left hr_le_pow (by positivity)
      _ = (2 : ℝ) ^ (ε ^ 2 * n / 10 + ((n : ℝ) - t - ε ^ 2 * n / 10)) :=
          (Real.rpow_add two_pos _ _).symm
      _ = (2 : ℝ) ^ ((n : ℝ) - t) := by ring_nf
      _ ≤ (TauCeti.generalizedHammingWeight (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n) r : ℝ) :=
          hdr_real

/-- Asymptotic near-half-rate lower bound on the binary Reed–Muller code dimension:
for all sufficiently large `n` and `n / 2 - sqrt (n * log₂ n) ≤ d`,
`2 ^ n * exp (-6 * log n) ≤ dim RM(n, d)`. -/
theorem dim_reedMullerCode_ge_of_near_half :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ d : ℕ,
      (n : ℝ) / 2 - Real.sqrt ((n : ℝ) * Real.logb 2 n) ≤ d →
      (2 : ℝ) ^ n * Real.exp (-6 * Real.log (n : ℝ)) ≤
        (Module.finrank (ZMod 2) (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n) : ℝ) := by
  have h1 : ∀ᶠ n : ℕ in Filter.atTop, 4 ≤ n := Filter.eventually_ge_atTop 4
  have h2 : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ Real.logb 2 (n : ℝ) :=
    logb_two_tendsto_atTop.eventually (Filter.eventually_ge_atTop 2)
  have h3 : ∀ᶠ n : ℕ in Filter.atTop, Real.logb 2 (n : ℝ) / (n : ℝ) ≤ 1 / 16 :=
    logb_two_div_tendsto_zero.eventually (Iic_mem_nhds (by norm_num))
  filter_upwards [h1, h2, h3] with n hn4 hlog2 hratio d hd
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_le : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hdim_eq :
      Module.finrank (ZMod 2) (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n) =
        ∑ k ∈ Finset.range (d + 1), n.choose k :=
    ReedMuller.finrank_reedMullerCode_zmod_two n d
  rw [hdim_eq]
  by_cases hnd : n ≤ d
  · have hsum_eq : (∑ k ∈ Finset.range (d + 1), n.choose k) = 2 ^ n := by
      have hsub : Finset.range (n + 1) ⊆ Finset.range (d + 1) :=
        Finset.range_mono (Nat.succ_le_succ hnd)
      rw [← Nat.sum_range_choose n]
      symm
      exact Finset.sum_subset hsub fun k _ hk ↦
        Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge (fun hle ↦
          hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))))
    rw [hsum_eq]
    push_cast
    have hexp_le : Real.exp (-6 * Real.log (n : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1_le
      linarith
    calc (2 : ℝ) ^ n * Real.exp (-6 * Real.log (n : ℝ))
        ≤ (2 : ℝ) ^ n * 1 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = (2 : ℝ) ^ n := mul_one _
  · push Not at hnd
    have hdn : d ≤ n := hnd.le
    have hsqrt_div_le : Real.sqrt (Real.logb 2 (n : ℝ) / n) ≤ 1 / 4 := by
      have hsq : (1 / 4 : ℝ) ^ 2 = 1 / 16 := by norm_num
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4), hsq]
      exact Real.sqrt_le_sqrt hratio
    have hsqrt_mul_le : Real.sqrt ((n : ℝ) * Real.logb 2 n) ≤ (n : ℝ) / 4 := by
      have h2 : Real.sqrt (Real.logb 2 (n : ℝ) / n) * n =
          Real.sqrt ((n : ℝ) * Real.logb 2 n) :=
        sqrt_div_mul_eq (by linarith) hn_pos
      nlinarith [hsqrt_div_le, hn_pos]
    have hsqrt_ge_two : 2 ≤ Real.sqrt ((n : ℝ) * Real.logb 2 n) := by
      have hn4_r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
      have hmul : 8 ≤ (n : ℝ) * Real.logb 2 n := by nlinarith
      have h4 : (2 : ℝ) ^ 2 ≤ (n : ℝ) * Real.logb 2 n := by linarith
      exact (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm.trans_le (Real.sqrt_le_sqrt h4)
    let arg : ℝ := (n : ℝ) / 2 - Real.sqrt ((n : ℝ) * Real.logb 2 n)
    have harg_nonneg : 0 ≤ arg := by
      dsimp [arg]
      linarith
    let k : ℕ := Nat.ceil arg
    have hk_le_d : k ≤ d := Nat.ceil_le.mpr hd
    have hk_le_n : k ≤ n := hk_le_d.trans hdn
    have harg_le_k : arg ≤ k := Nat.le_ceil arg
    have hk_lt_half : (k : ℝ) ≤ (n : ℝ) / 2 := by
      have hceil_lt := Nat.ceil_lt_add_one harg_nonneg
      dsimp [arg] at hceil_lt
      linarith
    have hchoose_le : (n.choose k : ℝ) ≤
        ((∑ j ∈ Finset.range (d + 1), n.choose j : ℕ) : ℝ) := by
      exact_mod_cast Finset.single_le_sum (f := fun j ↦ n.choose j)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le_d))
    refine le_trans ?_ hchoose_le
    have hsand := Real.exp_mul_binEntropy_div_le_choose (by omega : 0 < n) hk_le_n
    refine le_trans ?_ hsand
    let x : ℝ := 1 - 2 * (k : ℝ) / n
    have hx_nonneg : 0 ≤ x := by
      dsimp [x]
      rw [sub_nonneg, div_le_one hn_pos]
      linarith
    have hx_le_two_sqrt : x ≤ 2 * Real.sqrt (Real.logb 2 (n : ℝ) / n) := by
      have heq_sqrt : Real.sqrt ((n : ℝ) * Real.logb 2 n) / n =
          Real.sqrt (Real.logb 2 (n : ℝ) / n) :=
        sqrt_mul_div_eq (by linarith) hn_pos
      have hdiv := div_le_div_of_nonneg_right harg_le_k hn_pos.le
      have h2 := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 2)
      have hl : 2 * (((n : ℝ) / 2 - Real.sqrt ((n : ℝ) * Real.logb 2 n)) / n) =
          1 - 2 * Real.sqrt (Real.logb 2 (n : ℝ) / n) := by
        rw [← heq_sqrt]
        field_simp [hn_pos.ne']
      have h2k : 2 * (k : ℝ) / n = 2 * ((k : ℝ) / n) := by ring
      have hx_eq : x = 1 - 2 * (k : ℝ) / n := rfl
      dsimp [arg] at h2
      linarith only [h2, hl, h2k, hx_eq]
    have hx_le_half : x ≤ 1 / 2 := hx_le_two_sqrt.trans (by linarith)
    have hkn_eq : (k : ℝ) / n = (1 - x) / 2 := by
      dsimp [x]
      field_simp [hn_pos.ne']
      ring
    have hent_lb : Real.log 2 * (1 - x ^ 2) ≤ Real.binEntropy ((k : ℝ) / n) := by
      rw [hkn_eq]
      have h1 := one_sub_x_sq_le_binEntropy_half_sub ⟨hx_nonneg, hx_le_half⟩
      rw [le_div_iff₀ (Real.log_pos (by norm_num))] at h1
      linarith
    have hxsq_le : x ^ 2 ≤ 4 * (Real.logb 2 (n : ℝ) / n) := by
      have h1 : x ^ 2 ≤ (2 * Real.sqrt (Real.logb 2 (n : ℝ) / n)) ^ 2 :=
        pow_le_pow_left₀ hx_nonneg hx_le_two_sqrt 2
      refine h1.trans_eq ?_
      rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hn_pos.le)]
      norm_num
    have hexp_ge : (n : ℝ) * Real.log 2 - 4 * Real.log (n : ℝ) ≤
        (n : ℝ) * Real.binEntropy ((k : ℝ) / n) := by
      have hlogb_eq : Real.log 2 * Real.logb 2 (n : ℝ) = Real.log (n : ℝ) := by
        rw [Real.logb]
        field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
      have hmul := mul_le_mul_of_nonneg_left hent_lb hn_pos.le
      refine le_trans ?_ hmul
      have h1 : (n : ℝ) * (Real.log 2 * (1 - x ^ 2)) ≥
          (n : ℝ) * (Real.log 2 * (1 - 4 * (Real.logb 2 (n : ℝ) / n))) := by
        gcongr
      refine le_trans ?_ h1
      have h2 : (n : ℝ) * (Real.log 2 * (1 - 4 * (Real.logb 2 (n : ℝ) / n))) =
          (n : ℝ) * Real.log 2 - 4 * (Real.log 2 * Real.logb 2 (n : ℝ)) := by
        field_simp [hn_pos.ne']
      rw [h2, hlogb_eq]
    have hrexp : (2 : ℝ) ^ n * Real.exp (-4 * Real.log (n : ℝ)) ≤
        Real.exp ((n : ℝ) * Real.binEntropy ((k : ℝ) / n)) := by
      have hpow : (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log two_pos]
      rw [hpow, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hdiv_le : (2 : ℝ) ^ n * Real.exp (-6 * Real.log (n : ℝ)) ≤
        (2 : ℝ) ^ n * Real.exp (-4 * Real.log (n : ℝ)) / ((n : ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity)]
      have hpoly : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by nlinarith
      have hmul_exp : ((n : ℝ) + 1) * Real.exp (-6 * Real.log (n : ℝ)) ≤
          Real.exp (-4 * Real.log (n : ℝ)) := by
        have hnsq : (n : ℝ) ^ 2 = Real.exp (2 * Real.log (n : ℝ)) := by
          rw [show (2 : ℝ) * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
            Real.exp_nat_mul, Real.exp_log hn_pos]
        calc ((n : ℝ) + 1) * Real.exp (-6 * Real.log (n : ℝ))
            ≤ (n : ℝ) ^ 2 * Real.exp (-6 * Real.log (n : ℝ)) :=
              mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
          _ = Real.exp (2 * Real.log (n : ℝ)) * Real.exp (-6 * Real.log (n : ℝ)) := by rw [hnsq]
          _ = Real.exp (-4 * Real.log (n : ℝ)) := by rw [← Real.exp_add]; ring_nf
      calc (2 : ℝ) ^ n * Real.exp (-6 * Real.log (n : ℝ)) * ((n : ℝ) + 1)
          = (2 : ℝ) ^ n * (((n : ℝ) + 1) * Real.exp (-6 * Real.log (n : ℝ))) := by ring
        _ ≤ (2 : ℝ) ^ n * Real.exp (-4 * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul_exp (by positivity)
    exact hdiv_le.trans (div_le_div_of_nonneg_right hrexp (by positivity))

/-- Non-asymptotic redundancy upper bound for near-half-rate binary Reed–Muller codes:
for all `1 ≤ n` and `d ≥ n / 2 + sqrt (n * log₂ n) - 1`,
`2 ^ n - dim RM(n, d) ≤ 2 ^ n / n ^ 2`. -/
theorem card_sub_dim_reedMullerCode_le {n d : ℕ} (hn : 1 ≤ n)
    (hd : (n : ℝ) / 2 + Real.sqrt ((n : ℝ) * Real.logb 2 n) - 1 ≤ d) :
    (2 : ℝ) ^ n -
        (Module.finrank (ZMod 2) (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n) : ℝ) ≤
      (2 : ℝ) ^ n / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_le : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hdim_eq :
      Module.finrank (ZMod 2) (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n) =
        ∑ k ∈ Finset.range (d + 1), n.choose k :=
    ReedMuller.finrank_reedMullerCode_zmod_two n d
  rw [hdim_eq]
  by_cases hnd : n ≤ d
  · have hsum_eq : (∑ k ∈ Finset.range (d + 1), n.choose k) = 2 ^ n := by
      have hsub : Finset.range (n + 1) ⊆ Finset.range (d + 1) :=
        Finset.range_mono (Nat.succ_le_succ hnd)
      rw [← Nat.sum_range_choose n]
      symm
      exact Finset.sum_subset hsub fun k _ hk ↦
        Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge (fun hle ↦
          hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))))
    rw [hsum_eq]
    push_cast
    rw [sub_self]
    positivity
  · push Not at hnd
    let s : ℕ := n - (d + 1)
    have hs_add : (d + 1) + (s + 1) = n + 1 := by omega
    have hsplit : ∑ k ∈ Finset.range (n + 1), n.choose k =
        (∑ k ∈ Finset.range (d + 1), n.choose k) +
          ∑ j ∈ Finset.range (s + 1), n.choose (d + 1 + j) := by
      rw [← hs_add, Finset.sum_range_add]
    have hsymm : ∑ j ∈ Finset.range (s + 1), n.choose (d + 1 + j) =
        ∑ k ∈ Finset.range (s + 1), n.choose k := by
      have heq1 : ∑ j ∈ Finset.range (s + 1), n.choose (d + 1 + j) =
          ∑ j ∈ Finset.range (s + 1), n.choose (s + 1 - 1 - j) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hle : d + 1 + j ≤ n := by omega
        rw [← Nat.choose_symm hle]
        congr 1
        omega
      rw [heq1, Finset.sum_range_reflect (fun k ↦ n.choose k) (s + 1)]
    have hdiff_eq :
        (2 : ℝ) ^ n - ((∑ k ∈ Finset.range (d + 1), n.choose k : ℕ) : ℝ) =
          ((∑ k ∈ Finset.range (s + 1), n.choose k : ℕ) : ℝ) := by
      have hnat : 2 ^ n = (∑ k ∈ Finset.range (d + 1), n.choose k) +
          ∑ k ∈ Finset.range (s + 1), n.choose k := by
        rw [← Nat.sum_range_choose n, hsplit, hsymm]
      have hcast : (2 : ℝ) ^ n = ((∑ k ∈ Finset.range (d + 1), n.choose k : ℕ) : ℝ) +
          ((∑ k ∈ Finset.range (s + 1), n.choose k : ℕ) : ℝ) := by
        exact_mod_cast hnat
      linarith
    rw [hdiff_eq]
    have hs_cast : (s : ℝ) = (n : ℝ) - d - 1 := by
      dsimp [s]
      rw [Nat.cast_sub (by omega : d + 1 ≤ n), Nat.cast_add, Nat.cast_one]
      ring
    have hs_le_real : (s : ℝ) ≤ (n : ℝ) / 2 - Real.sqrt ((n : ℝ) * Real.logb 2 n) := by
      linarith
    have hlogb_nonneg : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg (by norm_num) hn1_le
    have hs_div_le : (s : ℝ) / n ≤ 1 / 2 - Real.sqrt (Real.logb 2 (n : ℝ) / n) := by
      have heq_sqrt : Real.sqrt ((n : ℝ) * Real.logb 2 n) / n =
          Real.sqrt (Real.logb 2 (n : ℝ) / n) :=
        sqrt_mul_div_eq hlogb_nonneg hn_pos
      have hdiv := div_le_div_of_nonneg_right hs_le_real hn_pos.le
      rw [sub_div, heq_sqrt] at hdiv
      refine hdiv.trans_eq ?_
      field_simp [hn_pos.ne']
    have hs_div_half : (s : ℝ) / n ≤ 1 / 2 :=
      hs_div_le.trans (sub_le_self _ (Real.sqrt_nonneg _))
    refine (sum_choose_le_two_rpow_binEntropy hn hs_div_half).trans ?_
    let x : ℝ := 1 - 2 * (s : ℝ) / n
    have h2s : 2 * (s : ℝ) / n = 2 * ((s : ℝ) / n) := by ring
    have hx_eq : x = 1 - 2 * (s : ℝ) / n := rfl
    have hx_nonneg : 0 ≤ x := by linarith only [hs_div_half, h2s, hx_eq]
    have hx_le_one : x ≤ 1 := by
      have hnn : 0 ≤ 2 * (s : ℝ) / n := by positivity
      linarith only [hnn, hx_eq]
    have hx_ge_two_sqrt : 2 * Real.sqrt (Real.logb 2 (n : ℝ) / n) ≤ x := by
      linarith only [hs_div_le, h2s, hx_eq]
    have hsn_eq : (s : ℝ) / n = (1 - x) / 2 := by
      dsimp [x]
      field_simp [hn_pos.ne']
      ring
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hxsq_ge : 4 * (Real.logb 2 (n : ℝ) / n) ≤ x ^ 2 := by
      have h1 : (2 * Real.sqrt (Real.logb 2 (n : ℝ) / n)) ^ 2 ≤ x ^ 2 :=
        pow_le_pow_left₀ (by positivity) hx_ge_two_sqrt 2
      refine h1.trans_eq' ?_
      rw [mul_pow, Real.sq_sqrt (div_nonneg hlogb_nonneg hn_pos.le)]
      norm_num
    have hexp_le :
        Real.binEntropy ((s : ℝ) / n) / Real.log 2 * n ≤ (n : ℝ) - 2 * Real.logb 2 (n : ℝ) := by
      rw [hsn_eq]
      have h1 := binEntropy_half_sub_div_two_le ⟨hx_nonneg, hx_le_one⟩
      have h2 : 2 * Real.logb 2 (n : ℝ) / n ≤ x ^ 2 / (2 * Real.log 2) := by
        have h3 : 4 * (Real.logb 2 (n : ℝ) / n) / (2 * Real.log 2) ≤ x ^ 2 / (2 * Real.log 2) :=
          div_le_div_of_nonneg_right hxsq_ge (by positivity)
        refine le_trans ?_ h3
        rw [div_le_div_iff₀ hn_pos (by positivity)]
        have h4 : 2 * Real.logb 2 (n : ℝ) * (2 * Real.log 2) ≤ 4 * Real.logb 2 (n : ℝ) := by
          nlinarith [hlogb_nonneg, hlog2_lt]
        calc 2 * Real.logb 2 (n : ℝ) * (2 * Real.log 2)
            ≤ 4 * Real.logb 2 (n : ℝ) := h4
          _ = 4 * (Real.logb 2 (n : ℝ) / n) * n := by field_simp [hn_pos.ne']
      have h3 : Real.binEntropy ((1 - x) / 2) / Real.log 2 ≤ 1 - 2 * Real.logb 2 (n : ℝ) / n :=
        h1.trans (by linarith only [h1, h2])
      have hmul := mul_le_mul_of_nonneg_right h3 hn_pos.le
      refine hmul.trans_eq ?_
      field_simp [hn_pos.ne']
    have hpow_le : (2 : ℝ) ^ (Real.binEntropy ((s : ℝ) / n) / Real.log 2 * n) ≤
        (2 : ℝ) ^ ((n : ℝ) - 2 * Real.logb 2 (n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    refine hpow_le.trans_eq ?_
    rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_natCast, Real.rpow_neg two_pos.le,
      show (2 : ℝ) * Real.logb 2 (n : ℝ) = Real.logb 2 (n : ℝ) * ((2 : ℕ) : ℝ) by ring,
      Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) hn_pos, Real.rpow_natCast,
      div_eq_mul_inv]

end ReedMullerBoundsAndRatio

end Papers.arxiv_2501_05748
