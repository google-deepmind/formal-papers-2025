module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Liu, Muhammad Aamir Ali, Yanrong An,
   "New Interval Calculus with Application to Interval Differential Equations", arXiv:2511.21696
   (v1), https://arxiv.org/abs/2511.21696. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Papers.arxiv_2511_21696.Integral

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Worked Integration Examples from Section 5

This module formalizes the three concrete examples of Section 5 in Liu, Ali, and An,
*New Interval Calculus with Application to Interval Differential Equations* (`arXiv:2511.21696v1`):

- `example_ftc_quadratic` (L1756–1785): `F(t) = [t, t^2 + 1]` on `[0, 1]`, comparing the exact
  Newton--Leibniz integral `(IR) ∫_0^1 F'(t) dt = [0, 2] = F 1 - F 0` with `gH`-integration
  `[3/4, 5/4] ≠ [1, 1]`.
- `example_ex31` (`\label{ex31}`, L1848–1867): integration by parts for `F(t) = [t^2, 2t + 1]`
  and `G(t) = [t, t^2 + 1]` on `[0, 1]`.
- `example_ex32` (`\label{ex32}`, L1872–1882): mixed real-interval integration by parts for
  `F(t) = [t^2, 2t + 1]` and `G(t) = 2 - t` on `[0, 1]`, involving `Real.artanh (Real.sqrt 2 / 2)`.

## Source correspondence

Corresponds to `New_interval_operator.tex` (L1756–1882):
- L1756–1785: `example_ftc_quadratic`.
- `\label{ex31}` (L1848–1867): `example_ex31`.
- `\label{ex32}` (L1872–1882): `example_ex32`.
-/

public section

namespace Papers.arxiv_2511_21696

open MeasureTheory NumericalAnalysis

noncomputable section

private theorem ext_clog_ex {a b : RI} (hc : a.c = b.c) (hlw : Real.log a.w = Real.log b.w) :
    a = b :=
  RI.ext_cr hc ((Real.log_injOn_pos a.w_pos b.w_pos) hlw)

/-- Example (L1756–1785): `F(t) = [t, t^2 + 1]` on `[0, 1]` satisfies
`(IR) ∫_0^1 F'(t) dt = ⟨1; 1⟩ = [0, 2] = F 1 - F 0`, whereas `F'_{gH}(t)` equals `[2t, 1]` on
`[0, 1/2]` and `[1, 2t]` on `[1/2, 1]`, whose componentwise integral `[3/4, 5/4]` differs from
`F(1) ⊖_{gH} F(0) = [1, 1]`. -/
theorem example_ftc_quadratic :
    let F : ℝ → RI := fun t ↦ ⟨t, t ^ 2 + 1, by nlinarith⟩
    let F' : ℝ → RI := fun t ↦
      RI.ofCR (t + 1 / 2) (Real.exp ((2 * t - 1) / (t ^ 2 - t + 1))) (Real.exp_pos _)
    IsPrimitiveOn F F' 0 1 ∧
    irIntegral F' 0 1 = ⟨0, 2, by norm_num⟩ ∧
    F 1 - F 0 = ⟨0, 2, by norm_num⟩ ∧
    (∀ t (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)),
      HasGHDerivWithinAt F ⟨2 * t, 1, by linarith [ht.2]⟩ (Set.Icc 0 1) t) ∧
    (∀ t (ht : t ∈ Set.Icc (1 / 2 : ℝ) 1),
      HasGHDerivWithinAt F ⟨1, 2 * t, by linarith [ht.1]⟩ (Set.Icc 0 1) t) ∧
    RealInterval.gHSub (F 1).toRealInterval (F 0).toRealInterval = RealInterval.singleton 1 ∧
    ((∫ t in (0 : ℝ)..(1 / 2 : ℝ), 2 * t) + (∫ _ in (1 / 2 : ℝ)..1, (1 : ℝ)) = 3 / 4 ∧
     (∫ _ in (0 : ℝ)..(1 / 2 : ℝ), (1 : ℝ)) + (∫ t in (1 / 2 : ℝ)..1, 2 * t) = 5 / 4) ∧
    RealInterval.singleton 1 ≠ (⟨3 / 4, 5 / 4, by norm_num⟩ : RealInterval) := by
  intro F F'
  have hquad_pos : ∀ t : ℝ, 0 < t ^ 2 - t + 1 := fun t ↦ by nlinarith
  have hprim : IsPrimitiveOn F F' 0 1 := by
    intro t _
    have hc : HasDerivWithinAt (fun s ↦ (F s).c) (t + 1 / 2) (Set.Icc 0 1) t := by
      have hfn : (fun s ↦ (F s).c) = fun s ↦ (s ^ 2 + s + 1) / 2 := by
        ext s; simp [F, RI.c_def]; ring
      rw [hfn]
      have hd : HasDerivAt (fun s : ℝ ↦ (s ^ 2 + s + 1) / 2) ((2 * t + 1) / 2) t := by
        have hsum := (((hasDerivAt_pow 2 t).fun_add (hasDerivAt_id' t)).add_const 1).div_const 2
        convert hsum using 1; norm_num
      convert hd.hasDerivWithinAt (s := Set.Icc 0 1) using 1; ring
    have hw : HasDerivWithinAt (fun s ↦ (F s).w) ((2 * t - 1) / 2) (Set.Icc 0 1) t := by
      have hfn : (fun s ↦ (F s).w) = fun s ↦ (s ^ 2 - s + 1) / 2 := by
        ext s; simp [F, RI.w_def]; ring
      rw [hfn]
      have hd : HasDerivAt (fun s : ℝ ↦ (s ^ 2 - s + 1) / 2) ((2 * t - 1) / 2) t := by
        have hsum := (((hasDerivAt_pow 2 t).fun_sub (hasDerivAt_id' t)).add_const 1).div_const 2
        convert hsum using 1; norm_num
      exact hd.hasDerivWithinAt
    have hRI := hasDerivWithinAt_ri_of_c_w hc hw
    convert hRI using 2
    have hFw : (F t).w = (t ^ 2 - t + 1) / 2 := by simp [F, RI.w_def]; ring
    rw [hFw]; field_simp [(hquad_pos t).ne']
  have hcont : ContinuousOn F' (Set.Icc 0 1) := by
    rw [continuousOn_ri_iff_c_w]
    refine ⟨?_, ?_⟩
    · simp only [F', RI.ofCR_c]
      exact (continuous_id.add continuous_const).continuousOn
    · simp only [F', RI.ofCR_w]
      refine Real.continuous_exp.comp_continuousOn fun t _ ↦ ?_
      have hne : t ^ 2 - t + 1 ≠ 0 := (hquad_pos t).ne'
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  have hsub_val : F 1 - F 0 = ⟨0, 2, by norm_num⟩ := by
    apply ext_clog_ex
    · rw [RI.sub_c]; simp [F, RI.c_def]; norm_num
    · rw [RI.sub_log_w]; simp [F, RI.w_def]
  have hint_val : irIntegral F' 0 1 = ⟨0, 2, by norm_num⟩ := by
    rw [← irIntegral_eq_sub_of_isPrimitiveOn (by norm_num) hcont hprim]
    exact hsub_val
  have hgh : ∀ t : ℝ, HasGHDerivWithinAt F
      ⟨min 1 (2 * t), max 1 (2 * t), min_le_max⟩ (Set.Icc 0 1) t := fun t ↦ by
    have hlo : HasDerivWithinAt (fun s ↦ (F s).lo) 1 (Set.Icc 0 1) t :=
      (hasDerivAt_id t).hasDerivWithinAt
    have hhi : HasDerivWithinAt (fun s ↦ (F s).hi) (2 * t) (Set.Icc 0 1) t := by
      have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 1) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).add_const 1
      exact hd.hasDerivWithinAt
    exact hasGHDerivWithinAt_of_endpoints hlo hhi
  refine ⟨hprim, hint_val, hsub_val, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    convert hgh t using 1
    ext <;> simp [min_eq_right (by linarith [ht.2] : 2 * t ≤ 1),
      max_eq_left (by linarith [ht.2] : 2 * t ≤ 1)]
  · intro t ht
    convert hgh t using 1
    ext <;> simp [min_eq_left (by linarith [ht.1] : 1 ≤ 2 * t),
      max_eq_right (by linarith [ht.1] : 1 ≤ 2 * t)]
  · ext <;> simp [RealInterval.gHSub_lo, RealInterval.gHSub_hi, RealInterval.singleton_lo,
      RealInterval.singleton_hi, F]
  · have h1 : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), 2 * t = 1 / 4 := by
      have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ t ^ 2) (f' := fun t ↦ 2 * t)
        (fun x _ ↦ by simpa using hasDerivAt_pow 2 x)
        ((continuous_const.mul continuous_id).intervalIntegrable 0 (1 / 2))
      rw [hd]; norm_num
    have h2 : ∫ t in (1 / 2 : ℝ)..1, 2 * t = 3 / 4 := by
      have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ t ^ 2) (f' := fun t ↦ 2 * t)
        (fun x _ ↦ by simpa using hasDerivAt_pow 2 x)
        ((continuous_const.mul continuous_id).intervalIntegrable (1 / 2) 1)
      rw [hd]; norm_num
    rw [h1, h2]
    norm_num
  · intro h
    have hlo := congrArg RealInterval.lo h
    norm_num at hlo

private noncomputable def quadTestIvf (t : ℝ) : RI :=
  if h : t ∈ Set.Icc (0 : ℝ) 1 then ⟨t ^ 2, 2 * t + 1, by nlinarith [h.1, h.2]⟩ else 0

private lemma quadTestIvf_eq {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    quadTestIvf t = ⟨t ^ 2, 2 * t + 1, by nlinarith [ht.1, ht.2]⟩ := by
  dsimp only [quadTestIvf]
  split_ifs
  rfl

private lemma quadTestIvf_c_eq {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (quadTestIvf t).c = (t ^ 2 + 2 * t + 1) / 2 := by
  rw [quadTestIvf_eq ht]; simp [RI.c_def]; ring

private lemma quadTestIvf_w_eq {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (quadTestIvf t).w = (-t ^ 2 + 2 * t + 1) / 2 := by
  rw [quadTestIvf_eq ht]; simp [RI.w_def]; ring

private lemma quadTestIvf_primitive :
    IsPrimitiveOn quadTestIvf (fun t ↦
      RI.ofCR (t + 1) (Real.exp ((-2 * t + 2) / (-t ^ 2 + 2 * t + 1))) (Real.exp_pos _)) 0 1 := by
  intro t ht
  have hF_pos : 0 < -t ^ 2 + 2 * t + 1 := by nlinarith [ht.1, ht.2]
  have hc : HasDerivWithinAt (fun s ↦ (quadTestIvf s).c) (t + 1) (Set.Icc 0 1) t := by
    have hd : HasDerivAt (fun s : ℝ ↦ (s ^ 2 + 2 * s + 1) / 2) (t + 1) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
        simpa using (hasDerivAt_id' t).const_mul 2
      have hd1 := (((hasDerivAt_pow 2 t).fun_add hlin).add_const 1).div_const 2
      convert hd1 using 1; norm_num; ring
    exact hd.hasDerivWithinAt.congr (fun s hs ↦ quadTestIvf_c_eq hs) (quadTestIvf_c_eq ht)
  have hw : HasDerivWithinAt (fun s ↦ (quadTestIvf s).w) (-t + 1) (Set.Icc 0 1) t := by
    have hd : HasDerivAt (fun s : ℝ ↦ (-s ^ 2 + 2 * s + 1) / 2) (-t + 1) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
        simpa using (hasDerivAt_id' t).const_mul 2
      have hd1 := (((hasDerivAt_pow 2 t).fun_neg.fun_add hlin).add_const 1).div_const 2
      convert hd1 using 1; norm_num; ring
    exact hd.hasDerivWithinAt.congr (fun s hs ↦ quadTestIvf_w_eq hs) (quadTestIvf_w_eq ht)
  have hRI := hasDerivWithinAt_ri_of_c_w hc hw
  convert hRI using 2
  rw [quadTestIvf_w_eq ht]
  field_simp [hF_pos.ne']

private lemma quadTestIvf_deriv_continuousOn :
    ContinuousOn (fun t ↦
      RI.ofCR (t + 1) (Real.exp ((-2 * t + 2) / (-t ^ 2 + 2 * t + 1))) (Real.exp_pos _))
      (Set.Icc 0 1) := by
  rw [continuousOn_ri_iff_c_w]
  refine ⟨?_, ?_⟩
  · simp only [RI.ofCR_c]
    exact (continuous_id.add continuous_const).continuousOn
  · simp only [RI.ofCR_w]
    refine Real.continuous_exp.comp_continuousOn fun t ht ↦ ?_
    have hne : -t ^ 2 + 2 * t + 1 ≠ 0 := by nlinarith [ht.1, ht.2]
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))

/-- Example `\label{ex31}`: integration by parts for `F(t) = [t^2, 2t + 1]` on `[0, 1]` and
`G(t) = [t, t^2 + 1]` on `[0, 1]` evaluates to `⟨11/4; 2^(-log 2)⟩`. -/
theorem example_ex31 :
    let F : ℝ → RI := fun t ↦
      if h : t ∈ Set.Icc (0 : ℝ) 1 then ⟨t ^ 2, 2 * t + 1, by nlinarith [h.1, h.2]⟩ else 0
    let G : ℝ → RI := fun t ↦ ⟨t, t ^ 2 + 1, by nlinarith⟩
    let F' : ℝ → RI := fun t ↦
      RI.ofCR (t + 1) (Real.exp ((-2 * t + 2) / (-t ^ 2 + 2 * t + 1))) (Real.exp_pos _)
    let G' : ℝ → RI := fun t ↦
      RI.ofCR (t + 1 / 2) (Real.exp ((2 * t - 1) / (t ^ 2 - t + 1))) (Real.exp_pos _)
    IsPrimitiveOn F F' 0 1 ∧ IsPrimitiveOn G G' 0 1 ∧
    irIntegral (fun t ↦ F t * G' t) 0 1 + irIntegral (fun t ↦ F' t * G t) 0 1 =
      RI.ofCR (11 / 4) ((2 : ℝ) ^ (-Real.log 2)) (Real.rpow_pos_of_pos (by norm_num) _) ∧
    F 1 * G 1 - F 0 * G 0 =
      RI.ofCR (11 / 4) ((2 : ℝ) ^ (-Real.log 2)) (Real.rpow_pos_of_pos (by norm_num) _) := by
  intro F G F' G'
  have hF_eq : F = quadTestIvf := rfl
  have hF : IsPrimitiveOn F F' 0 1 := by rw [hF_eq]; exact quadTestIvf_primitive
  have hG : IsPrimitiveOn G G' 0 1 := example_ftc_quadratic.1
  have hF'_cont : ContinuousOn F' (Set.Icc 0 1) := quadTestIvf_deriv_continuousOn
  have hG'_cont : ContinuousOn G' (Set.Icc 0 1) := by
    rw [continuousOn_ri_iff_c_w]
    refine ⟨?_, ?_⟩
    · simp only [G', RI.ofCR_c]
      exact (continuous_id.add continuous_const).continuousOn
    · simp only [G', RI.ofCR_w]
      refine Real.continuous_exp.comp_continuousOn fun t _ ↦ ?_
      have hne : t ^ 2 - t + 1 ≠ 0 := by nlinarith
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  have hF1 : F 1 = ⟨1, 3, by norm_num⟩ := by
    rw [hF_eq, quadTestIvf_eq (by norm_num)]; norm_num
  have hF0 : F 0 = ⟨0, 1, by norm_num⟩ := by
    rw [hF_eq, quadTestIvf_eq (by norm_num)]; norm_num
  have hbd : F 1 * G 1 - F 0 * G 0 =
      RI.ofCR (11 / 4) ((2 : ℝ) ^ (-Real.log 2)) (Real.rpow_pos_of_pos (by norm_num) _) := by
    apply ext_clog_ex
    · rw [RI.sub_c, RI.mul_c, RI.mul_c, RI.ofCR_c, hF1, hF0]
      simp [G, RI.c_def]; norm_num
    · rw [RI.sub_log_w, RI.mul_log_w, RI.mul_log_w, RI.ofCR_w, Real.log_rpow (by norm_num)]
      have hF1w : (F 1).w = 1 := by rw [hF1, RI.w_def]; norm_num
      have hF0w : (F 0).w = 1 / 2 := by rw [hF0, RI.w_def]; norm_num
      have hG0w : (G 0).w = 1 / 2 := by simp [G, RI.w_def]
      rw [hF1w, hF0w, hG0w, Real.log_one, zero_mul, zero_sub, one_div, Real.log_inv]
      ring
  have hparts := irIntegral_parts (by norm_num) hF hF'_cont hG hG'_cont
  rw [add_comm] at hparts
  exact ⟨hF, hG, hparts.symm.trans hbd, hbd⟩

/-- Example `\label{ex32}`: mixed integration by parts for `F(t) = [t^2, 2t + 1]` on `[0, 1]`
and `G(t) = 2 - t` on `[0, 1]`. -/
theorem example_ex32 :
    let F : ℝ → RI := fun t ↦
      if h : t ∈ Set.Icc (0 : ℝ) 1 then ⟨t ^ 2, 2 * t + 1, by nlinarith [h.1, h.2]⟩ else 0
    let F' : ℝ → RI := fun t ↦
      RI.ofCR (t + 1) (Real.exp ((-2 * t + 2) / (-t ^ 2 + 2 * t + 1))) (Real.exp_pos _)
    let G : ℝ → ℝ := fun t ↦ 2 - t
    let G' : ℝ → ℝ := fun _ ↦ -1
    let a₁ := 2 + Real.log 2 - 2 * Real.sqrt 2 * Real.artanh (Real.sqrt 2 / 2)
    let a₂ := -2 + Real.log 2 + 2 * Real.sqrt 2 * Real.artanh (Real.sqrt 2 / 2)
    irIntegral (fun t ↦ F t * RI.ofReal (G' t)) 0 1 =
      RI.ofCR (-7 / 6) (Real.exp a₁) (Real.exp_pos _) ∧
    irIntegral (fun t ↦ F' t * RI.ofReal (G t)) 0 1 =
      RI.ofCR (13 / 6) (Real.exp a₂) (Real.exp_pos _) ∧
    F 1 * RI.ofReal (G 1) - F 0 * RI.ofReal (G 0) = ⟨-3, 5, by norm_num⟩ := by
  intro F F' G G' a₁ a₂
  have hF_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < -t ^ 2 + 2 * t + 1 := fun t ht ↦ by
    nlinarith [ht.1, ht.2]
  have hF_eq : F = quadTestIvf := rfl
  have hF : IsPrimitiveOn F F' 0 1 := by rw [hF_eq]; exact quadTestIvf_primitive
  have hF'_cont : ContinuousOn F' (Set.Icc 0 1) := quadTestIvf_deriv_continuousOn
  have hG : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt G (G' x) (Set.Icc 0 1) x := by
    intro x _
    have hfn : G = (fun _ ↦ (2 : ℝ)) - id := rfl
    rw [hfn]
    simpa using (hasDerivWithinAt_const x (Set.Icc 0 1) (2 : ℝ)).sub
      (hasDerivWithinAt_id x (Set.Icc 0 1))
  have hF1 : F 1 = ⟨1, 3, by norm_num⟩ := by
    rw [hF_eq, quadTestIvf_eq (by norm_num)]; norm_num
  have hF0 : F 0 = ⟨0, 1, by norm_num⟩ := by
    rw [hF_eq, quadTestIvf_eq (by norm_num)]; norm_num
  have hbd : F 1 * RI.ofReal (G 1) - F 0 * RI.ofReal (G 0) = ⟨-3, 5, by norm_num⟩ := by
    apply ext_clog_ex
    · rw [RI.sub_c, RI.mul_c, RI.mul_c, RI.ofReal_c, RI.ofReal_c, hF1, hF0]
      simp [G, RI.c_def]; norm_num
    · rw [RI.sub_log_w, RI.mul_log_w, RI.mul_log_w, RI.ofReal_log_w, RI.ofReal_log_w]
      have hF1w : (F 1).w = 1 := by rw [hF1, RI.w_def]; norm_num
      have hF0w : (F 0).w = 1 / 2 := by rw [hF0, RI.w_def]; norm_num
      have hG1 : G 1 = 1 := by simp [G]; norm_num
      have hG0 : G 0 = 2 := by simp [G]
      have hlw : Real.log (⟨-3, 5, by norm_num⟩ : RI).w = Real.log 4 := by
        simp [RI.w_def]; norm_num
      rw [hF1w, hF0w, hG1, hG0, hlw, Real.log_one, zero_mul, zero_sub,
        show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow, one_div, Real.log_inv]
      push_cast; ring
  have hI1 : irIntegral (fun t ↦ F t * RI.ofReal (G' t)) 0 1 =
      RI.ofCR (-7 / 6) (Real.exp a₁) (Real.exp_pos _) := by
    have hcont : ContinuousOn (fun t ↦ F t * RI.ofReal (G' t)) (Set.Icc 0 1) := by
      rw [continuousOn_ri_iff_c_w]
      refine ⟨?_, ?_⟩
      · have hcont_c : ContinuousOn (fun t : ℝ ↦ -(t ^ 2 + 2 * t + 1) / 2) (Set.Icc 0 1) :=
          ((((continuous_pow 2).add (continuous_const.mul continuous_id)).add
            continuous_const).neg.div_const 2).continuousOn
        refine hcont_c.congr fun t ht ↦ ?_
        rw [RI.mul_c, RI.ofReal_c, hF_eq, quadTestIvf_c_eq ht]
        simp only [G']; ring
      · have hcont_w : ContinuousOn
            (fun t : ℝ ↦ Real.exp (-Real.log ((-t ^ 2 + 2 * t + 1) / 2))) (Set.Icc 0 1) := by
          refine Real.continuous_exp.comp_continuousOn
            (ContinuousOn.neg (ContinuousOn.log ?_ fun t ht ↦ by linarith [hF_pos t ht]))
          exact (((continuous_pow 2).neg.add (continuous_const.mul continuous_id)).add
            continuous_const).div_const 2 |>.continuousOn
        refine hcont_w.congr fun t ht ↦ ?_
        rw [← Real.exp_log (F t * RI.ofReal (G' t)).w_pos, RI.mul_log_w, RI.ofReal_log_w,
          hF_eq, quadTestIvf_w_eq ht]
        simp only [G']; ring_nf
    have hint1 := irIntegrableOn_of_continuousOn hcont
    apply ext_clog_ex
    · rw [irIntegral_c (by norm_num) hint1, RI.ofCR_c]
      have hc_eq : Set.EqOn (fun t ↦ (F t * RI.ofReal (G' t)).c)
          (fun t ↦ -((t ^ 2 + 2 * t + 1) / 2)) (Set.uIcc 0 1) := fun t ht ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at ht
        dsimp only
        rw [RI.mul_c, RI.ofReal_c, hF_eq, quadTestIvf_c_eq ht]
        simp only [G']; ring
      rw [intervalIntegral.integral_congr hc_eq]
      have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ -(t ^ 3 / 6 + t ^ 2 / 2 + t / 2))
        (f' := fun t : ℝ ↦ -((t ^ 2 + 2 * t + 1) / 2))
        (fun x _ ↦ by
          have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 6) (x ^ 2 / 2) x := by
            convert (hasDerivAt_pow 3 x).div_const 6 using 1; norm_num; ring
          have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
            convert (hasDerivAt_pow 2 x).div_const 2 using 1; norm_num
          have h3 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) x := by
            convert (hasDerivAt_id' x).div_const 2 using 1
          have hsum := ((h1.fun_add h2).fun_add h3).fun_neg
          convert hsum using 1; ring)
        (((((continuous_pow 2).add (continuous_const.mul continuous_id)).add
          continuous_const).div_const 2).neg.intervalIntegrable 0 1)
      rw [hd]; norm_num
    · rw [irIntegral_log_w (by norm_num) hint1, RI.ofCR_w, Real.log_exp]
      have hw_eq : Set.EqOn (fun t ↦ Real.log (F t * RI.ofReal (G' t)).w)
          (fun t ↦ -Real.log ((-t ^ 2 + 2 * t + 1) / 2)) (Set.uIcc 0 1) := fun t ht ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at ht
        dsimp only
        rw [RI.mul_log_w, RI.ofReal_log_w, hF_eq, quadTestIvf_w_eq ht]
        simp only [G']; ring
      rw [intervalIntegral.integral_congr hw_eq, intervalIntegral.integral_neg]
      let s := Real.sqrt 2
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
      have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hs_gt1 : 1 < s := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      let H : ℝ → ℝ := fun t ↦
        (t - 1) * Real.log ((-t ^ 2 + 2 * t + 1) / 2) - 2 * t +
          2 * s * Real.artanh ((t - 1) / s)
      have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t - 1) / s ∈ Set.Ioo (-1 : ℝ) 1 := fun t ht ↦ by
        refine ⟨?_, ?_⟩
        · rw [lt_div_iff₀ hs_pos]; linarith [ht.1, hs_gt1]
        · rw [div_lt_one hs_pos]; linarith [ht.2, hs_pos]
      have hH_cont : ContinuousOn H (Set.Icc 0 1) := by
        intro t ht
        refine (((continuous_id.sub continuous_const).continuousAt.mul
          (ContinuousAt.log (by fun_prop) (by linarith [hF_pos t ht]))).sub
          (continuous_const.mul continuous_id).continuousAt).continuousWithinAt.add ?_
        have hlin : ContinuousAt (fun x : ℝ ↦ (x - 1) / s) t := by fun_prop
        exact (continuousAt_const.mul
          (ContinuousAt.comp (g := Real.artanh) (f := fun x : ℝ ↦ (x - 1) / s)
            (Real.continuousAt_artanh (hmem t ht)) hlin)).continuousWithinAt
      have hH_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          HasDerivAt H (Real.log ((-t ^ 2 + 2 * t + 1) / 2)) t := by
        intro t ht
        have htp := hF_pos t (Set.Ioo_subset_Icc_self ht)
        have hm := hmem t (Set.Ioo_subset_Icc_self ht)
        have hq : HasDerivAt (fun x : ℝ ↦ (-x ^ 2 + 2 * x + 1) / 2) (-t + 1) t := by
          have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
            simpa using (hasDerivAt_id' t).const_mul 2
          have hd := (((hasDerivAt_pow 2 t).fun_neg.fun_add hlin).add_const 1).div_const 2
          convert hd using 1; norm_num; ring
        have hlog : HasDerivAt (fun x : ℝ ↦ Real.log ((-x ^ 2 + 2 * x + 1) / 2))
            ((-t + 1) / ((-t ^ 2 + 2 * t + 1) / 2)) t :=
          hq.log (by linarith)
        have hprod := ((hasDerivAt_id' t).sub_const 1).fun_mul hlog
        have hart : HasDerivAt (fun x : ℝ ↦ 2 * s * Real.artanh ((x - 1) / s))
            (2 * s * ((1 - ((t - 1) / s) ^ 2)⁻¹ * (1 / s))) t := by
          have hlin : HasDerivAt (fun x : ℝ ↦ (x - 1) / s) (1 / s) t := by
            convert ((hasDerivAt_id' t).sub_const 1).div_const s using 1
          exact (hlin.artanh hm).const_mul (2 * s)
        have h2t : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
          simpa using (hasDerivAt_id' t).const_mul 2
        have hall := (hprod.fun_sub h2t).fun_add hart
        convert hall using 1
        have hsne : s ≠ 0 := hs_pos.ne'
        have hden : 2 - (t - 1) ^ 2 ≠ 0 := by linarith
        have h1m : 1 - ((t - 1) / s) ^ 2 = (2 - (t - 1) ^ 2) / 2 := by
          field_simp [hsne]; rw [hs2]; ring
        have hquad_eq : (-t ^ 2 + 2 * t + 1) / 2 = (2 - (t - 1) ^ 2) / 2 := by ring
        rw [h1m, hquad_eq]
        field_simp [hden, hsne]
        ring
      have hint_art := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
        hH_cont hH_deriv (ContinuousOn.intervalIntegrable_of_Icc (by norm_num) (by
          intro t ht
          exact (ContinuousAt.log (by fun_prop) (by linarith [hF_pos t ht])).continuousWithinAt))
      rw [hint_art]
      have hH1 : H 1 = -2 := by simp [H, Real.artanh_zero]
      have hH0 : H 0 = Real.log 2 - 2 * s * Real.artanh (s / 2) := by
        have hneg : (-1 : ℝ) / s = -(s / 2) := by
          rw [neg_div]; congr 1
          field_simp [hs_pos.ne']
          exact hs2.symm
        have h0val : ((- (0 : ℝ) ^ 2 + 0 + 1) / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
        simp only [H, zero_sub, mul_zero, sub_zero]
        rw [h0val, Real.log_inv, hneg, Real.artanh_neg_eq_neg_artanh]
        ring
      rw [hH1, hH0]
      simp only [a₁, s]
      ring
  have hparts := irIntegral_parts_real (by norm_num) hF hF'_cont hG continuousOn_const
  rw [hbd, hI1] at hparts
  have hI2 : irIntegral (fun t ↦ F' t * RI.ofReal (G t)) 0 1 =
      RI.ofCR (13 / 6) (Real.exp a₂) (Real.exp_pos _) := by
    have heq := eq_sub_of_add_eq' hparts.symm
    rw [heq]
    apply ext_clog_ex
    · rw [RI.sub_c, RI.ofCR_c, RI.ofCR_c]; simp [RI.c_def]; norm_num
    · rw [RI.sub_log_w, RI.ofCR_w, RI.ofCR_w, Real.log_exp, Real.log_exp]
      have hlw : Real.log (⟨-3, 5, by norm_num⟩ : RI).w = Real.log 4 := by
        simp [RI.w_def]; norm_num
      rw [hlw, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      push_cast
      simp only [a₁, a₂]
      ring
  exact ⟨hI1, hI2, hbd⟩

end

end Papers.arxiv_2511_21696
