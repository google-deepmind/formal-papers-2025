module

/-
Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulin Aubert, Etienne Chevalier, Vathana
   Ly Vath, "Option market making with hedging-induced market impact", arXiv:2511.02518 (v2),
   https://arxiv.org/abs/2511.02518, DOI: https://doi.org/10.1080/1350486X.2026.2671725.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02518.CountingMartingaleBounds
public import Papers.arxiv_2511_02518.Strategies
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Pathwise Variation of Constants for Hawkes Intensities and Market Impact

Formalization of the pathwise exponential Stieltjes integration-by-parts operator, Fubini-Tonelli
integral estimates for nondecreasing intervention processes, the variation-of-constants formula for
controlled linear Hawkes SDEs, and the pathwise resilient-impact, spread, and mid-price bounds from
Paulin Aubert, Etienne Chevalier, and Vathana Ly Vath, *Option market making with hedging-induced
market impact* (`main.tex`, `arXiv:2511.02518v2`, §2.1.3 &
Appendix A.1).

## Main declarations

- **Exponential Stieltjes convolution (`monotoneExpResidual`)**:
  `monotoneExpResidual`, `monotoneExpResidual_def`, `monotoneExpResidual_apply`,
  `monotoneExpResidual_zero`, `monotoneExpResidual_nonneg`, `monotoneExpResidual_le`,
  `monotoneExpResidual_add`, `monotoneExpResidual_const_mul`, `monotoneExpResidual_step_eq`,
  `countingStieltjesIntegral_exp_eq_monotoneExpResidual`, `setIntegral_monotoneExpResidual_le`.
- **Variation of constants for linear SDEs (`main.tex` lines 1580–1588)**:
  `variationOfConstants_linear_integral_eq`, `linearHawkesSDE_eq_variationOfConstants`.
- **Pathwise resilient, spread, and mid-price impact bounds (`main.tex` Eqs. 1705, 1716, 1728)**:
  `resilientTrajectory_abs_le`, `spreadTrajectory_le`, `midPriceTrajectory_abs_le`.

## Source correspondence

- `main.tex` lines 1580–1602 (variation of constants & Tonelli-Fubini bound in Lemma A.2):
  `monotoneExpResidual_nonneg`, `monotoneExpResidual_le`, `setIntegral_monotoneExpResidual_le`,
  `linearHawkesSDE_eq_variationOfConstants`.
- `\label{EQN:market_making_bound_resilient_part}`, `\label{EQN:market_making_bound_spread}`,
  `\label{EQN:market_making_bound_mid_price}` (`main.tex` Eqs. 1705, 1716, 1728 in Prop. A.1):
  `resilientTrajectory_abs_le`, `spreadTrajectory_le`, `midPriceTrajectory_abs_le`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2511_02518

section MonotoneExpResidual

/-- Integration-by-parts Stieltjes convolution
`∫_{(0, t]} e^{-a(t - u)} dH_u = H(t) - a ∫_{(0, t]} e^{-a(t - u)} H(u) du`
for a path `H : ℝ → ℝ` (`main.tex` lines 1588, 1599–1601). -/
def monotoneExpResidual (a : ℝ) (H : ℝ → ℝ) (t : ℝ) : ℝ :=
  H t - a * ∫ u in Ioc 0 t, Real.exp (-a * (t - u)) * H u

/-- Function-level unfolding of `monotoneExpResidual`. -/
theorem monotoneExpResidual_def (a : ℝ) (H : ℝ → ℝ) :
    monotoneExpResidual a H =
      fun t ↦ H t - a * ∫ u in Ioc 0 t, Real.exp (-a * (t - u)) * H u := by rfl

/-- Pointwise evaluation of `monotoneExpResidual`. -/
@[simp, grind =]
theorem monotoneExpResidual_apply (a : ℝ) (H : ℝ → ℝ) (t : ℝ) :
    monotoneExpResidual a H t =
      H t - a * ∫ u in Ioc 0 t, Real.exp (-a * (t - u)) * H u := by rfl

/-- At `t = 0`, `monotoneExpResidual a H 0 = H 0`. -/
theorem monotoneExpResidual_zero (a : ℝ) (H : ℝ → ℝ) :
    monotoneExpResidual a H 0 = H 0 := by
  simp [monotoneExpResidual_apply]

/-- Closed-form exponential kernel integral `∫_{(0, t]} a * e^{-a(t - u)} du = 1 - e^{-at}`. -/
theorem setIntegral_mul_exp_sub_Ioc {a t : ℝ} (ht : 0 ≤ t) :
    ∫ u in Ioc 0 t, a * Real.exp (-a * (t - u)) = 1 - Real.exp (-a * t) := by
  have hderiv : ∀ u ∈ uIcc 0 t,
      HasDerivAt (fun x ↦ Real.exp (-a * (t - x))) (a * Real.exp (-a * (t - u))) u := by
    intro u _
    have hlin : HasDerivAt (fun x ↦ -a * (t - x)) a u := by
      simpa using ((hasDerivAt_id u).const_sub t).const_mul (-a)
    simpa [mul_comm] using hlin.exp
  have hint : IntervalIntegrable (fun u ↦ a * Real.exp (-a * (t - u))) volume 0 t :=
    (Continuous.mul continuous_const
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))))
      |>.intervalIntegrable 0 t
  rw [← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [sub_zero, Real.exp_zero]

/-- Integrability of `u ↦ e^{-a(t - u)} * H u` on `Ioc 0 t` for monotone `H` on `[0, t]`. -/
theorem integrableOn_exp_mul_of_monoOn {H : ℝ → ℝ} (a : ℝ) {t : ℝ}
    (hmono : MonotoneOn H (Icc 0 t)) :
    IntegrableOn (fun u ↦ Real.exp (-a * (t - u)) * H u) (Ioc 0 t) := by
  have hH_int : IntegrableOn H (Ioc 0 t) := by
    rw [← integrableOn_Icc_iff_integrableOn_Ioc]
    exact hmono.integrableOn_isCompact isCompact_Icc
  have hexp_cont : ContinuousOn (fun u ↦ Real.exp (-a * (t - u))) (Icc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
      |>.continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hexp_cont
  refine hH_int.bdd_mul (c := C) (hexp_cont.mono Ioc_subset_Icc_self |>.aestronglyMeasurable
    measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact hC u ⟨hu.1.le, hu.2⟩

/-- Nonnegativity `0 ≤ monotoneExpResidual a H t` for nondecreasing `H` with `0 ≤ H 0` and `0 ≤ a`
(`main.tex` line 1599). -/
theorem monotoneExpResidual_nonneg {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) {H : ℝ → ℝ}
    (h0 : 0 ≤ H 0) (hmono : MonotoneOn H (Icc 0 t)) :
    0 ≤ monotoneExpResidual a H t := by
  rw [monotoneExpResidual_apply]
  have hHt : 0 ≤ H t := h0.trans (hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht)
  have hint := integrableOn_exp_mul_of_monoOn a hmono
  have hexp_int : IntegrableOn (fun u ↦ Real.exp (-a * (t - u)) * H t) (Ioc 0 t) :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
      |>.integrableOn_Ioc).mul_const (H t)
  have hmono_int : ∫ u in Ioc 0 t, Real.exp (-a * (t - u)) * H u ≤
      ∫ u in Ioc 0 t, Real.exp (-a * (t - u)) * H t := by
    refine setIntegral_mono_on hint hexp_int measurableSet_Ioc fun u hu ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (hmono ⟨hu.1.le, hu.2⟩ ⟨ht, le_rfl⟩ hu.2) (Real.exp_nonneg _)
  have hmul_le : a * ∫ u in Ioc 0 t, Real.exp (-a * (t - u)) * H u ≤
      (1 - Real.exp (-a * t)) * H t := by
    calc a * ∫ u in Ioc 0 t, Real.exp (-a * (t - u)) * H u
        ≤ a * ∫ u in Ioc 0 t, Real.exp (-a * (t - u)) * H t :=
          mul_le_mul_of_nonneg_left hmono_int ha
      _ = (∫ u in Ioc 0 t, a * Real.exp (-a * (t - u))) * H t := by
          rw [integral_mul_const, ← mul_assoc, ← integral_const_mul]
      _ = (1 - Real.exp (-a * t)) * H t := by rw [setIntegral_mul_exp_sub_Ioc ht]
  have hexp_pos : 0 ≤ Real.exp (-a * t) * H t := mul_nonneg (Real.exp_nonneg _) hHt
  linarith

/-- Upper bound `monotoneExpResidual a H t ≤ H t` when `0 ≤ a`, `0 ≤ H 0`, and `H` is nondecreasing
on `[0, t]` (`main.tex` lines 1592, 1621). -/
theorem monotoneExpResidual_le {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) {H : ℝ → ℝ}
    (h0 : 0 ≤ H 0) (hmono : MonotoneOn H (Icc 0 t)) :
    monotoneExpResidual a H t ≤ H t := by
  rw [monotoneExpResidual_apply]
  have hnn : 0 ≤ a * ∫ u in Ioc 0 t, Real.exp (-a * (t - u)) * H u := by
    refine mul_nonneg ha (setIntegral_nonneg measurableSet_Ioc fun u hu ↦ ?_)
    exact mul_nonneg (Real.exp_nonneg _) (h0.trans (hmono ⟨le_rfl, ht⟩ ⟨hu.1.le, hu.2⟩ hu.1.le))
  linarith

/-- Additivity of `monotoneExpResidual` on integrable paths. -/
theorem monotoneExpResidual_add (a : ℝ) {H₁ H₂ : ℝ → ℝ} {t : ℝ}
    (h₁ : IntegrableOn (fun u ↦ Real.exp (-a * (t - u)) * H₁ u) (Ioc 0 t))
    (h₂ : IntegrableOn (fun u ↦ Real.exp (-a * (t - u)) * H₂ u) (Ioc 0 t)) :
    monotoneExpResidual a (fun u ↦ H₁ u + H₂ u) t =
      monotoneExpResidual a H₁ t + monotoneExpResidual a H₂ t := by
  simp only [monotoneExpResidual_apply, mul_add]
  rw [integral_add h₁ h₂]; ring

/-- Scalar homogeneity of `monotoneExpResidual`. -/
theorem monotoneExpResidual_const_mul (a c : ℝ) (H : ℝ → ℝ) (t : ℝ) :
    monotoneExpResidual a (fun u ↦ c * H u) t = c * monotoneExpResidual a H t := by
  simp only [monotoneExpResidual_apply]
  have heq : (fun u ↦ Real.exp (-a * (t - u)) * (c * H u)) =
      fun u ↦ c * (Real.exp (-a * (t - u)) * H u) := funext fun _ ↦ by ring
  rw [heq, integral_const_mul]; ring

/-- Single-step indicator identity: for `0 < s`,
`monotoneExpResidual a (fun u ↦ if s ≤ u then 1 else 0) t` equals `e^{-a(t - s)}` if `s ≤ t`
and `0` otherwise. -/
theorem monotoneExpResidual_step_eq (a : ℝ) {s t : ℝ} (hs : 0 < s) :
    monotoneExpResidual a (fun u ↦ if s ≤ u then (1 : ℝ) else 0) t =
      if s ≤ t then Real.exp (-a * (t - s)) else 0 := by
  rw [monotoneExpResidual_apply]
  by_cases hst : s ≤ t
  · simp only [hst, ↓reduceIte]
    have hsplit : ∫ u in Ioc 0 t, Real.exp (-a * (t - u)) * (if s ≤ u then (1 : ℝ) else 0) =
        ∫ u in Ioc s t, Real.exp (-a * (t - u)) := by
      have hunion : Ioc 0 t = Ioc 0 s ∪ Ioc s t := (Ioc_union_Ioc_eq_Ioc hs.le hst).symm
      have hdisj : Disjoint (Ioc 0 s) (Ioc s t) := Ioc_disjoint_Ioc_of_le le_rfl
      have hint : IntegrableOn (fun u ↦ Real.exp (-a * (t - u)) *
          if s ≤ u then (1 : ℝ) else 0) (Ioc 0 t) := by
        refine integrableOn_exp_mul_of_monoOn a fun x _ y _ hxy ↦ ?_
        split_ifs with hx hy
        · exact le_rfl
        · exact absurd (hx.trans hxy) hy
        · norm_num
        · exact le_rfl
      rw [hunion, setIntegral_union hdisj measurableSet_Ioc
        (hint.mono_set (hunion ▸ subset_union_left))
        (hint.mono_set (hunion ▸ subset_union_right))]
      have hleft : ∫ u in Ioc 0 s,
          Real.exp (-a * (t - u)) * (if s ≤ u then (1 : ℝ) else 0) = 0 := by
        have hae : ∀ᵐ u ∂volume.restrict (Ioc 0 s),
            Real.exp (-a * (t - u)) * (if s ≤ u then (1 : ℝ) else 0) = 0 := by
          have hno_s : ∀ᵐ u ∂volume, u ≠ s := by simp [ae_iff]
          filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hno_s] with u hu hne
          have hlt : u < s := lt_of_le_of_ne hu.2 hne
          simp [hlt.not_ge]
        exact integral_eq_zero_of_ae hae
      have hright : ∫ u in Ioc s t,
          Real.exp (-a * (t - u)) * (if s ≤ u then (1 : ℝ) else 0) =
          ∫ u in Ioc s t, Real.exp (-a * (t - u)) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
        simp [hu.1.le]
      rw [hleft, zero_add, hright]
    rw [hsplit, ← integral_const_mul]
    have hderiv : ∀ u ∈ uIcc s t,
        HasDerivAt (fun x ↦ Real.exp (-a * (t - x))) (a * Real.exp (-a * (t - u))) u := by
      intro u _
      have hlin : HasDerivAt (fun x ↦ -a * (t - x)) a u := by
        simpa using ((hasDerivAt_id u).const_sub t).const_mul (-a)
      simpa [mul_comm] using hlin.exp
    have hint_st : IntervalIntegrable (fun u ↦ a * Real.exp (-a * (t - u))) volume s t :=
      (Continuous.mul continuous_const
        (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))))
        |>.intervalIntegrable s t
    rw [← intervalIntegral.integral_of_le hst,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_st]
    simp [sub_self, Real.exp_zero]
  · simp only [hst, ↓reduceIte, zero_sub, neg_eq_zero]
    have hlt : t < s := not_le.mp hst
    have hzero : ∫ u in Ioc 0 t, Real.exp (-a * (t - u)) * (if s ≤ u then (1 : ℝ) else 0) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
      simp [(hu.2.trans_lt hlt).not_ge]
    rw [hzero, mul_zero]

/-- For an orderly jump sequence `τ` with `0 < τ 0 ω`, the jump sum
`countingStieltjesIntegral (fun u ↦ e^{-a(t - u)}) τ t ω` coincides identically with
`monotoneExpResidual a (fun u ↦ seqCountingProcess τ u ω) t`. -/
theorem countingStieltjesIntegral_exp_eq_monotoneExpResidual (a : ℝ) {Ω : Type*}
    {τ : ℕ → Ω → ℝ} {ω : Ω} (hτ : IsOrderlyJumpSeq (fun n ↦ τ n ω))
    (hτ0 : 0 < τ 0 ω) (t : ℝ) :
    countingStieltjesIntegral (fun u ↦ Real.exp (-a * (t - u))) τ t ω =
      monotoneExpResidual a (fun u ↦ seqCountingProcess τ u ω) t := by
  let M := epochCount (fun n ↦ τ n ω) t
  have hseq_eq : ∀ u ≤ t, seqCountingProcess τ u ω =
      ∑ j ∈ Finset.range M, if τ j ω ≤ u then (1 : ℝ) else 0 := by
    intro u hu
    rw [seqCountingProcess_eq_epochCount hτ u]
    have hsub : epochCount (fun n ↦ τ n ω) u ≤ M := epochCount_mono hτ hu
    have hsum : ∑ j ∈ Finset.range M, (if τ j ω ≤ u then (1 : ℝ) else 0) =
        ∑ j ∈ Finset.range (epochCount (fun n ↦ τ n ω) u), (1 : ℝ) := by
      rw [← Finset.sum_subset (Finset.range_mono hsub)]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_le : τ j ω ≤ u := (add_one_le_epochCount_iff hτ j u).mp (Finset.mem_range.mp hj)
        simp [hj_le]
      · intro j _ hj_not
        have hj_gt : u < τ j ω := not_le.mp fun hle ↦
          hj_not (Finset.mem_range.mpr ((add_one_le_epochCount_iff hτ j u).mpr hle))
        simp [hj_gt.not_ge]
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [countingStieltjesIntegral_eq_sum_epochCount _ hτ hτ0 t, monotoneExpResidual_apply,
    hseq_eq t le_rfl]
  have hint_congr : ∫ u in Ioc 0 t, Real.exp (-a * (t - u)) * seqCountingProcess τ u ω =
      ∫ u in Ioc 0 t, ∑ j ∈ Finset.range M,
        Real.exp (-a * (t - u)) * (if τ j ω ≤ u then (1 : ℝ) else 0) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    rw [hseq_eq u hu.2, Finset.mul_sum]
  have hint_j (j : ℕ) : IntegrableOn
      (fun u ↦ Real.exp (-a * (t - u)) * if τ j ω ≤ u then (1 : ℝ) else 0) (Ioc 0 t) := by
    refine integrableOn_exp_mul_of_monoOn a fun x _ y _ hxy ↦ ?_
    split_ifs with hx hy
    · exact le_rfl
    · exact absurd (hx.trans hxy) hy
    · norm_num
    · exact le_rfl
  rw [hint_congr, integral_finsetSum (Finset.range M) (fun j _ ↦ hint_j j), Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_pos : 0 < τ j ω := hτ0.trans_le (hτ.strictMono.monotone (Nat.zero_le j))
  have hj_le : τ j ω ≤ t := (add_one_le_epochCount_iff hτ j t).mp (Finset.mem_range.mp hj)
  have hstep := monotoneExpResidual_step_eq a (t := t) hj_pos
  rw [monotoneExpResidual_apply] at hstep
  simp only [hj_le, ↓reduceIte] at hstep ⊢
  exact hstep.symm

/-- Pathwise Tonelli-Fubini integral bound (`main.tex` lines 1599–1601): for nondecreasing `H`
on `[0, t]` with `0 ≤ H 0` and `0 < a`,
`∫ u in Ioc 0 t, monotoneExpResidual a H u ≤ H t / a`. -/
theorem setIntegral_monotoneExpResidual_le {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) {H : ℝ → ℝ}
    (h0 : 0 ≤ H 0) (hmono : MonotoneOn H (Icc 0 t)) :
    ∫ u in Ioc 0 t, monotoneExpResidual a H u ≤ H t / a := by
  have hH_int_Icc : IntegrableOn H (Icc 0 t) := hmono.integrableOn_isCompact isCompact_Icc
  have hH_int_Ioc : IntegrableOn H (Ioc 0 t) := hH_int_Icc.mono_set Ioc_subset_Icc_self
  let K : ℝ × ℝ → ℝ := fun p ↦
    if 0 < p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ t then a * Real.exp (-a * (p.1 - p.2)) * H p.2 else 0
  have hHt_nn : 0 ≤ H t := h0.trans (hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht)
  let box := (Ioc 0 t) ×ˢ (Ioc 0 t)
  let μbox := (volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))
  have hbox_eq : μbox = volume.restrict box := Measure.prod_restrict (Ioc 0 t) (Ioc 0 t)
  have hK_eq_prod : K = fun p : ℝ × ℝ ↦
      (if p.2 ≤ p.1 then (1 : ℝ) else 0) *
      ((Ioc 0 t).indicator (fun u ↦ a * Real.exp (-a * u)) p.1 *
        (Ioc 0 t).indicator (fun s ↦ Real.exp (a * s) * H s) p.2) := by
    ext ⟨u, s⟩
    by_cases hs0 : 0 < s <;> by_cases hsu : s ≤ u <;> by_cases hut : u ≤ t
    · have hs_le_t : s ≤ t := hsu.trans hut
      have hu0 : 0 < u := hs0.trans_le hsu
      have hu_mem : u ∈ Ioc 0 t := ⟨hu0, hut⟩
      have hs_mem : s ∈ Ioc 0 t := ⟨hs0, hs_le_t⟩
      simp only [K, hs0, hsu, hut, and_self, ↓reduceIte, indicator_of_mem hu_mem,
        indicator_of_mem hs_mem, one_mul]
      have hexp : Real.exp (-a * u) * Real.exp (a * s) = Real.exp (-a * (u - s)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc a * Real.exp (-a * (u - s)) * H s
          = a * (Real.exp (-a * u) * Real.exp (a * s)) * H s := by rw [hexp]
        _ = a * Real.exp (-a * u) * (Real.exp (a * s) * H s) := by ring
    · simp [K, hut]
    · simp [K, hsu]
    · simp [K, hsu]
    · simp [K, hs0]
    · simp [K, hs0, hut]
    · simp [K, hs0, hsu]
    · simp [K, hs0, hsu]
  have hK_aemeas : AEStronglyMeasurable K μbox := by
    rw [hK_eq_prod]
    have hm1 : Measurable fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then (1 : ℝ) else 0 :=
      Measurable.ite (measurableSet_le measurable_snd measurable_fst)
        measurable_const measurable_const
    have hf1 : Integrable ((Ioc 0 t).indicator (fun u ↦ a * Real.exp (-a * u)))
        (volume.restrict (Ioc 0 t)) := by
      have h1 : IntegrableOn (fun u ↦ a * Real.exp (-a * u)) (Ioc 0 t) :=
        (Continuous.mul continuous_const
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).integrableOn_Ioc
      exact h1.congr_fun
        (fun u hu ↦ (indicator_of_mem hu (fun u ↦ a * Real.exp (-a * u))).symm) measurableSet_Ioc
    have hf2 : Integrable ((Ioc 0 t).indicator (fun s ↦ Real.exp (a * s) * H s))
        (volume.restrict (Ioc 0 t)) := by
      have hexp_c : ContinuousOn (fun s ↦ Real.exp (a * s)) (Icc 0 t) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hexp_c
      have h2 : IntegrableOn (fun s ↦ Real.exp (a * s) * H s) (Ioc 0 t) := by
        refine hH_int_Ioc.bdd_mul (c := C)
          (hexp_c.mono Ioc_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioc) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact hC s ⟨hs.1.le, hs.2⟩
      exact h2.congr_fun
        (fun s hs ↦ (indicator_of_mem hs (fun s ↦ Real.exp (a * s) * H s)).symm) measurableSet_Ioc
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦
        (Ioc 0 t).indicator (fun u ↦ a * Real.exp (-a * u)) p.1 *
        (Ioc 0 t).indicator (fun s ↦ Real.exp (a * s) * H s) p.2) μbox :=
      hf1.mul_prod hf2
    exact hm1.aestronglyMeasurable.mul hprod_int.aestronglyMeasurable
  have hK_int : Integrable K μbox := by
    have hdom : Integrable (fun _ : ℝ × ℝ ↦ a * H t) μbox := integrable_const _
    refine hdom.mono hK_aemeas ?_
    rw [hbox_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with ⟨u, s⟩ hmem
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp only [K]
    split_ifs with hcond
    · have hs_nn : 0 ≤ H s := h0.trans (hmono ⟨le_rfl, ht⟩ ⟨hcond.1.le, hmem.2.2⟩ hcond.1.le)
      have h_le_Ht : H s ≤ H t := hmono ⟨hcond.1.le, hmem.2.2⟩ ⟨ht, le_rfl⟩ hmem.2.2
      have hexp_le : Real.exp (-a * (u - s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hcond.2.1])
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg ha.le (Real.exp_nonneg _)) hs_nn),
        abs_of_nonneg (mul_nonneg ha.le hHt_nn)]
      calc a * Real.exp (-a * (u - s)) * H s
          ≤ (a * 1) * H t := mul_le_mul (mul_le_mul_of_nonneg_left hexp_le ha.le)
            h_le_Ht hs_nn (by positivity)
        _ = a * H t := by ring
    · rw [abs_zero, abs_of_nonneg (mul_nonneg ha.le hHt_nn)]
      exact mul_nonneg ha.le hHt_nn
  have hslice_u : ∀ u ∈ Ioc 0 t,
      ∫ s in Ioc 0 t, K (u, s) = a * ∫ s in Ioc 0 u, Real.exp (-a * (u - s)) * H s := by
    intro u hu
    have hunion : Ioc 0 t = Ioc 0 u ∪ Ioc u t := (Ioc_union_Ioc_eq_Ioc hu.1.le hu.2).symm
    have hdisj : Disjoint (Ioc 0 u) (Ioc u t) := Ioc_disjoint_Ioc_of_le le_rfl
    have hslice_int : IntegrableOn (fun s ↦ K (u, s)) (Ioc 0 t) := by
      have heq_on : EqOn
          ((Ioc 0 u).indicator fun s ↦ a * (Real.exp (-a * (u - s)) * H s))
          (fun s ↦ K (u, s)) (Ioc 0 t) := by
        intro s hs
        dsimp only [K]
        by_cases hsu : s ≤ u
        · simp [hs.1, hsu, hu.2, mul_assoc]
        · simp [hsu, show s ∉ Ioc 0 u from fun h ↦ hsu h.2]
      have hbase_Ioc_u : IntegrableOn
          (fun s ↦ a * (Real.exp (-a * (u - s)) * H s)) (Ioc 0 u) :=
        (integrableOn_exp_mul_of_monoOn a (hmono.mono (Icc_subset_Icc_right hu.2))).const_mul a
      have hbase : IntegrableOn
          ((Ioc 0 u).indicator fun s ↦ a * (Real.exp (-a * (u - s)) * H s)) (Ioc 0 t) := by
        rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
          Measure.restrict_restrict measurableSet_Ioc]
        exact hbase_Ioc_u.mono_set inter_subset_left
      exact hbase.congr_fun heq_on measurableSet_Ioc
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc
      (hslice_int.mono_set (hunion ▸ subset_union_left))
      (hslice_int.mono_set (hunion ▸ subset_union_right))]
    have hright : ∫ s in Ioc u t, K (u, s) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      dsimp only [K]; simp [hs.1.not_ge]
    have hleft : ∫ s in Ioc 0 u, K (u, s) =
        a * ∫ s in Ioc 0 u, Real.exp (-a * (u - s)) * H s := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      dsimp only [K]; simp [hs.1, hs.2, hu.2, mul_assoc]
    rw [hleft, hright, add_zero]
  have hslice_s : ∀ s ∈ Ioc 0 t,
      ∫ u in Ioc 0 t, K (u, s) = (1 - Real.exp (-a * (t - s))) * H s := by
    intro s hs
    have hunion : Ioc 0 t = Ioc 0 s ∪ Ioc s t := (Ioc_union_Ioc_eq_Ioc hs.1.le hs.2).symm
    have hdisj : Disjoint (Ioc 0 s) (Ioc s t) := Ioc_disjoint_Ioc_of_le le_rfl
    have hslice_int : IntegrableOn (fun u ↦ K (u, s)) (Ioc 0 t) := by
      have hmeas_diff :
          ((Ioc s t).indicator fun u ↦ a * Real.exp (-a * (u - s)) * H s)
            =ᵐ[volume.restrict (Ioc 0 t)] fun u ↦ K (u, s) := by
        have hno_s : ∀ᵐ u ∂volume, u ≠ s := by simp [ae_iff]
        filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hno_s] with u hu hne
        dsimp only [K]
        by_cases hsu : s ≤ u
        · have hlt : s < u := lt_of_le_of_ne hsu hne.symm
          simp [hs.1, hsu, hu.2, hlt]
        · have hlt : u < s := not_le.mp hsu
          simp [hsu, show u ∉ Ioc s t from fun h ↦ (hlt.trans h.1).false]
      have hexp_c : IntegrableOn (fun u ↦ a * Real.exp (-a * (u - s)) * H s) (Ioc s t) :=
        ((Continuous.mul continuous_const
          (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))))
          |>.mul continuous_const).integrableOn_Ioc
      have hbase : IntegrableOn
          ((Ioc s t).indicator fun u ↦ a * Real.exp (-a * (u - s)) * H s) (Ioc 0 t) := by
        rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
          Measure.restrict_restrict measurableSet_Ioc]
        exact hexp_c.mono_set inter_subset_left
      exact hbase.congr hmeas_diff
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc
      (hslice_int.mono_set (hunion ▸ subset_union_left))
      (hslice_int.mono_set (hunion ▸ subset_union_right))]
    have hleft : ∫ u in Ioc 0 s, K (u, s) = 0 := by
      have hno_s : ∀ᵐ u ∂volume, u ≠ s := by simp [ae_iff]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hno_s] with u hu hne
      have hlt : u < s := lt_of_le_of_ne hu.2 hne
      dsimp only [K]; simp [hlt.not_ge]
    have hright : ∫ u in Ioc s t, K (u, s) = (1 - Real.exp (-a * (t - s))) * H s := by
      have hcongr : ∫ u in Ioc s t, K (u, s) =
          ∫ u in Ioc s t, (a * Real.exp (-a * (u - s))) * H s := by
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
        dsimp only [K]; simp [hs.1, hu.1.le, hu.2]
      rw [hcongr, integral_mul_const]
      have hderiv : ∀ u ∈ uIcc s t,
          HasDerivAt (fun x ↦ -Real.exp (-a * (x - s))) (a * Real.exp (-a * (u - s))) u := by
        intro u _
        have hlin : HasDerivAt (fun x ↦ -a * (x - s)) (-a) u := by
          simpa using ((hasDerivAt_id u).sub_const s).const_mul (-a)
        have hneg := hlin.exp.neg
        have hval : -(Real.exp (-a * (u - s)) * -a) = a * Real.exp (-a * (u - s)) := by ring
        exact hval ▸ hneg
      have hint_st : IntervalIntegrable (fun u ↦ a * Real.exp (-a * (u - s))) volume s t :=
        (Continuous.mul continuous_const
          (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))))
          |>.intervalIntegrable s t
      rw [← intervalIntegral.integral_of_le hs.2,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_st]
      simp [sub_self, Real.exp_zero, sub_eq_add_neg, add_comm]
    rw [hleft, zero_add, hright]
  have hfub := integral_prod K hK_int
  have hfub_symm := integral_prod_symm K hK_int
  have hlhs_eq : ∫ u in Ioc 0 t, (a * ∫ s in Ioc 0 u, Real.exp (-a * (u - s)) * H s) =
      ∫ s in Ioc 0 t, (1 - Real.exp (-a * (t - s))) * H s := by
    have h1 : ∫ u in Ioc 0 t, ∫ s in Ioc 0 t, K (u, s) =
        ∫ u in Ioc 0 t, (a * ∫ s in Ioc 0 u, Real.exp (-a * (u - s)) * H s) :=
      setIntegral_congr_fun measurableSet_Ioc hslice_u
    have h2 : ∫ s in Ioc 0 t, ∫ u in Ioc 0 t, K (u, s) =
        ∫ s in Ioc 0 t, (1 - Real.exp (-a * (t - s))) * H s :=
      setIntegral_congr_fun measurableSet_Ioc hslice_s
    exact h1.symm.trans (hfub.symm.trans (hfub_symm.trans h2))
  have hconv_int : IntegrableOn
      (fun u ↦ a * ∫ s in Ioc 0 u, Real.exp (-a * (u - s)) * H s) (Ioc 0 t) := by
    have hint_fub := hK_int.integral_prod_left
    exact hint_fub.congr (ae_restrict_of_forall_mem measurableSet_Ioc hslice_u)
  have hres_eq : ∫ u in Ioc 0 t, monotoneExpResidual a H u =
      ∫ s in Ioc 0 t, Real.exp (-a * (t - s)) * H s := by
    have hsub_fn : EqOn (monotoneExpResidual a H)
        (fun u ↦ H u - a * ∫ s in Ioc 0 u, Real.exp (-a * (u - s)) * H s) (Ioc 0 t) :=
      fun _ _ ↦ rfl
    rw [setIntegral_congr_fun measurableSet_Ioc hsub_fn, integral_sub hH_int_Ioc hconv_int, hlhs_eq]
    have hdiff_int : IntegrableOn (fun s ↦ (1 - Real.exp (-a * (t - s))) * H s) (Ioc 0 t) := by
      have heq_fn : (fun s ↦ (1 - Real.exp (-a * (t - s))) * H s) =
          fun s ↦ H s - Real.exp (-a * (t - s)) * H s := funext fun _ ↦ by ring
      rw [heq_fn]
      exact hH_int_Ioc.sub (integrableOn_exp_mul_of_monoOn a hmono)
    rw [← integral_sub hH_int_Ioc hdiff_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by ring
  rw [hres_eq, le_div_iff₀ ha]
  calc (∫ s in Ioc 0 t, Real.exp (-a * (t - s)) * H s) * a
      = a * ∫ s in Ioc 0 t, Real.exp (-a * (t - s)) * H s := mul_comm _ _
    _ ≤ (1 - Real.exp (-a * t)) * H t := by
        have hexp_int : IntegrableOn (fun u ↦ Real.exp (-a * (t - u)) * H t) (Ioc 0 t) :=
          ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
            |>.integrableOn_Ioc).mul_const (H t)
        have hmono_int : ∫ u in Ioc 0 t, Real.exp (-a * (t - u)) * H u ≤
            ∫ u in Ioc 0 t, Real.exp (-a * (t - u)) * H t :=
          setIntegral_mono_on (integrableOn_exp_mul_of_monoOn a hmono) hexp_int measurableSet_Ioc
            fun u hu ↦ mul_le_mul_of_nonneg_left
              (hmono ⟨hu.1.le, hu.2⟩ ⟨ht, le_rfl⟩ hu.2) (Real.exp_nonneg _)
        calc a * ∫ s in Ioc 0 t, Real.exp (-a * (t - s)) * H s
            ≤ a * ∫ u in Ioc 0 t, Real.exp (-a * (t - u)) * H t :=
              mul_le_mul_of_nonneg_left hmono_int ha.le
          _ = (∫ u in Ioc 0 t, a * Real.exp (-a * (t - u))) * H t := by
              rw [integral_mul_const, ← mul_assoc, ← integral_const_mul]
          _ = (1 - Real.exp (-a * t)) * H t := by rw [setIntegral_mul_exp_sub_Ioc ht]
    _ ≤ 1 * H t := mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos (-a * t)]) hHt_nn
    _ = H t := one_mul _

end MonotoneExpResidual

section VariationOfConstants

/-- Pathwise variation-of-constants identity for any trajectory `x : ℝ → ℝ` satisfying the linear
integral equation `x s = x0 - a * ∫ u in Ioc 0 s, x u + F s` on `[0, t]`:
`x t = e^{-at} x0 + monotoneExpResidual a F t`.
Proved via integration by parts on `Y(s) = ∫_0^s x(u) du` against `e^{as}`. -/
theorem variationOfConstants_linear_integral_eq {x F : ℝ → ℝ} {a x0 t : ℝ}
    (ht : 0 ≤ t) (hx_int : IntegrableOn x (Ioc 0 t))
    (hF_int : IntegrableOn F (Ioc 0 t))
    (hsol : ∀ s ∈ Icc 0 t, x s = x0 - a * (∫ u in Ioc 0 s, x u) + F s) :
    x t = Real.exp (-a * t) * x0 + monotoneExpResidual a F t := by
  let Y : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, x u
  have hx_ivl : IntervalIntegrable x volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hx_int
  have hY_ac : AbsolutelyContinuousOnInterval Y 0 t :=
    hx_ivl.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hZ_ac : AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (-a * (t - s))) 0 t := by
    let C_lip : ℝ≥0 := ⟨|a| * Real.exp (|a| * t), by positivity⟩
    have hlip : ∀ s ∈ Icc 0 t,
        ‖deriv (fun u ↦ Real.exp (-a * (t - u))) s‖ ≤ (C_lip : ℝ) := by
      intro s hs
      have hd : HasDerivAt (fun u ↦ Real.exp (-a * (t - u))) (a * Real.exp (-a * (t - s))) s := by
        have hlin : HasDerivAt (fun u ↦ -a * (t - u)) a s := by
          simpa using ((hasDerivAt_id s).const_sub t).const_mul (-a)
        simpa [mul_comm] using hlin.exp
      rw [hd.deriv, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg a)
      have hts : |t - s| ≤ t := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
      calc -a * (t - s) ≤ |-a * (t - s)| := le_abs_self _
        _ = |a| * |t - s| := by rw [abs_mul, abs_neg]
        _ ≤ |a| * t := mul_le_mul_of_nonneg_left hts (abs_nonneg a)
    have hdiff : Differentiable ℝ (fun u ↦ Real.exp (-a * (t - u))) :=
      Real.differentiable_exp.comp (differentiable_const _ |>.mul
        ((differentiable_const t).sub differentiable_id))
    have hmvt : LipschitzOnWith C_lip (fun s ↦ Real.exp (-a * (t - s))) (uIcc 0 t) :=
      Convex.lipschitzOnWith_of_nnNorm_deriv_le
        (fun s _ ↦ hdiff.differentiableAt)
        (fun s hs ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm]
          exact hlip s (by rwa [uIcc_of_le ht] at hs))
        (convex_uIcc 0 t)
    exact hmvt.absolutelyContinuousOnInterval
  have hY_deriv : ∀ᵐ s, s ∈ uIoc 0 t → HasDerivAt Y (x s) s := by
    filter_upwards [hx_ivl.ae_hasDerivAt_integral] with s hs hmem
    exact hs (Ioc_subset_Icc_self hmem) 0 left_mem_uIcc
  have hZ_deriv : ∀ᵐ s, s ∈ uIoc 0 t →
      HasDerivAt (fun u ↦ Real.exp (-a * (t - u))) (a * Real.exp (-a * (t - s))) s := by
    refine ae_of_all _ fun s _ ↦ ?_
    have hlin : HasDerivAt (fun u ↦ -a * (t - u)) a s := by
      simpa using ((hasDerivAt_id s).const_sub t).const_mul (-a)
    simpa [mul_comm] using hlin.exp
  have hibp := hZ_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hY_ac hZ_deriv hY_deriv
  have hibp_simp : ∫ s in (0 : ℝ)..t, Real.exp (-a * (t - s)) * x s =
      Y t - ∫ s in (0 : ℝ)..t, (a * Real.exp (-a * (t - s))) * Y s := by
    rw [hibp]
    simp [Y, sub_self, Real.exp_zero]
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht] at hibp_simp
  have hY_eq : ∀ s ∈ Icc 0 t, Y s = ∫ u in Ioc 0 s, x u := fun s hs ↦
    intervalIntegral.integral_of_le hs.1
  have hF_exp_int : IntegrableOn (fun s ↦ Real.exp (-a * (t - s)) * F s) (Ioc 0 t) := by
    have hexp_cont : ContinuousOn (fun s ↦ Real.exp (-a * (t - s))) (Icc 0 t) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
        |>.continuousOn
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hexp_cont
    refine hF_int.bdd_mul (c := C)
      (hexp_cont.mono Ioc_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hC s ⟨hs.1.le, hs.2⟩
  have hx_exp_int : IntegrableOn (fun s ↦ Real.exp (-a * (t - s)) * x s) (Ioc 0 t) := by
    have hexp_cont : ContinuousOn (fun s ↦ Real.exp (-a * (t - s))) (Icc 0 t) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
        |>.continuousOn
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hexp_cont
    refine hx_int.bdd_mul (c := C)
      (hexp_cont.mono Ioc_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hC s ⟨hs.1.le, hs.2⟩
  have hY_exp_int : IntegrableOn (fun s ↦ (a * Real.exp (-a * (t - s))) * Y s) (Ioc 0 t) := by
    exact ((Continuous.mul continuous_const
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))))
      |>.continuousOn.mul (hY_ac.continuousOn.mono (by rw [uIcc_of_le ht]))).integrableOn_Icc
      |>.mono_set Ioc_subset_Icc_self
  have hlin_int : IntegrableOn (fun s ↦ Real.exp (-a * (t - s)) * x0) (Ioc 0 t) :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
      |>.integrableOn_Ioc).mul_const x0
  have hsub_sol : ∫ s in Ioc 0 t,
      (Real.exp (-a * (t - s)) * x s + (a * Real.exp (-a * (t - s))) * Y s) =
      ∫ s in Ioc 0 t, (Real.exp (-a * (t - s)) * x0 + Real.exp (-a * (t - s)) * F s) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hs_sol := hsol s ⟨hs.1.le, hs.2⟩
    rw [← hY_eq s ⟨hs.1.le, hs.2⟩] at hs_sol
    rw [hs_sol]; ring
  have hlhs_yt : Y t = ∫ s in Ioc 0 t,
      (Real.exp (-a * (t - s)) * x s + (a * Real.exp (-a * (t - s))) * Y s) := by
    rw [integral_add hx_exp_int hY_exp_int]; linarith [hibp_simp]
  have hx0_int : a * ∫ s in Ioc 0 t, Real.exp (-a * (t - s)) * x0 =
      (1 - Real.exp (-a * t)) * x0 := by
    rw [integral_mul_const, ← mul_assoc, ← integral_const_mul, setIntegral_mul_exp_sub_Ioc ht]
  have hYt_val : a * Y t = (1 - Real.exp (-a * t)) * x0 +
      a * ∫ s in Ioc 0 t, Real.exp (-a * (t - s)) * F s := by
    rw [hlhs_yt, hsub_sol, integral_add hlin_int hF_exp_int, mul_add, hx0_int]
  have hxt := hsol t ⟨ht, le_rfl⟩
  rw [← hY_eq t ⟨ht, le_rfl⟩] at hxt
  rw [monotoneExpResidual_apply]
  linarith [hxt, hYt_val]

/-- Variation-of-constants representation of the controlled linear Hawkes intensity SDE
`λ_s = λ_0 + θ μ₀ s - θ ∫_{(0, s]} λ_u du + κ N_s + κ H_s` (`main.tex` Eqs. 9–10, lines 1580–1588):
with `a = θ - κ ≠ 0`,
`λ_t = e^{-at} λ_0 + (θ μ₀ / a) (1 - e^{-at}) + κ ∫_{(0, t]} e^{-a(t - u)} dM_u`
`+ κ monotoneExpResidual a H t`. -/
theorem linearHawkesSDE_eq_variationOfConstants {Ω : Type*} {N lam H : ℝ → Ω → ℝ}
    {τ : ℕ → Ω → ℝ} {θ μ0 κ lam0 t : ℝ} {ω : Ω}
    (ha : θ - κ ≠ 0) (ht : 0 ≤ t)
    (hτ : IsOrderlyJumpSeq (fun n ↦ τ n ω)) (hτ0 : 0 < τ 0 ω)
    (hN : ∀ s ∈ Icc 0 t, N s ω = seqCountingProcess τ s ω)
    (hlam_int : IntegrableOn (fun u ↦ lam u ω) (Ioc 0 t))
    (hH_mono : MonotoneOn (fun u ↦ H u ω) (Icc 0 t))
    (hsde : ∀ s ∈ Icc 0 t, lam s ω =
      lam0 + θ * μ0 * s - θ * (∫ u in Ioc 0 s, lam u ω) + κ * N s ω + κ * H s ω) :
    lam t ω = Real.exp (-(θ - κ) * t) * lam0 +
      (θ * μ0 / (θ - κ)) * (1 - Real.exp (-(θ - κ) * t)) +
      κ * martingaleStieltjesIntegral (fun u ↦ Real.exp (-(θ - κ) * (t - u))) τ lam t ω +
      κ * monotoneExpResidual (θ - κ) (fun u ↦ H u ω) t := by
  set a := θ - κ
  let F : ℝ → ℝ := fun s ↦
    θ * μ0 * s + κ * compensatedCount (seqCountingProcess τ) lam s ω + κ * H s ω
  have hsol_a : ∀ s ∈ Icc 0 t,
      lam s ω = lam0 - a * (∫ u in Ioc 0 s, lam u ω) + F s := by
    intro s hs
    have hsde_s := hsde s hs
    rw [hN s hs] at hsde_s
    dsimp only [F, a]
    rw [compensatedCount_apply, integratedIntensity_apply]
    linarith
  have hN_mono : MonotoneOn (fun s ↦ seqCountingProcess τ s ω) (Icc 0 t) :=
    fun x _ y _ hxy ↦ by
      dsimp only
      rw [seqCountingProcess_eq_epochCount hτ x, seqCountingProcess_eq_epochCount hτ y]
      exact_mod_cast epochCount_mono hτ hxy
  have hN_int : IntegrableOn (fun s ↦ seqCountingProcess τ s ω) (Ioc 0 t) := by
    rw [← integrableOn_Icc_iff_integrableOn_Ioc]
    exact hN_mono.integrableOn_isCompact isCompact_Icc
  have hΛ_cont : ContinuousOn (fun s ↦ integratedIntensity lam s ω) (Icc 0 t) := by
    have hIcc : IntegrableOn (fun u ↦ lam u ω) (Icc 0 t) := by
      rw [integrableOn_Icc_iff_integrableOn_Ioc]; exact hlam_int
    exact (intervalIntegral.continuousOn_primitive hIcc).congr fun s _ ↦
      integratedIntensity_apply lam s ω
  have hΛ_int : IntegrableOn (fun s ↦ integratedIntensity lam s ω) (Ioc 0 t) :=
    hΛ_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hH_int : IntegrableOn (fun u ↦ H u ω) (Ioc 0 t) := by
    rw [← integrableOn_Icc_iff_integrableOn_Ioc]
    exact hH_mono.integrableOn_isCompact isCompact_Icc
  have hlin_int : IntegrableOn (fun s ↦ θ * μ0 * s) (Ioc 0 t) :=
    (continuous_const.mul continuous_id).integrableOn_Ioc
  have hM_int : IntegrableOn
      (fun s ↦ compensatedCount (seqCountingProcess τ) lam s ω) (Ioc 0 t) := by
    have heq : (fun s ↦ compensatedCount (seqCountingProcess τ) lam s ω) =
        fun s ↦ seqCountingProcess τ s ω - integratedIntensity lam s ω :=
      funext fun s ↦ compensatedCount_apply _ _ s ω
    rw [heq]; exact hN_int.sub hΛ_int
  have hF_int : IntegrableOn F (Ioc 0 t) :=
    (hlin_int.add (hM_int.const_mul κ)).add (hH_int.const_mul κ)
  have hvoc := variationOfConstants_linear_integral_eq ht hlam_int hF_int hsol_a
  have hexp_bdd : ∀ g : ℝ → ℝ, IntegrableOn g (Ioc 0 t) →
      IntegrableOn (fun s ↦ Real.exp (-a * (t - s)) * g s) (Ioc 0 t) := by
    intro g hg
    have hexp_cont : ContinuousOn (fun s ↦ Real.exp (-a * (t - s))) (Icc 0 t) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
        |>.continuousOn
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hexp_cont
    refine hg.bdd_mul (c := C)
      (hexp_cont.mono Ioc_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hC s ⟨hs.1.le, hs.2⟩
  have hdrift_res : monotoneExpResidual a (fun s ↦ θ * μ0 * s) t =
      (θ * μ0 / a) * (1 - Real.exp (-a * t)) := by
    have hs_sol : ∀ s ∈ Icc 0 t,
        (θ * μ0 / a) * (1 - Real.exp (-a * s)) =
          0 - a * (∫ u in Ioc 0 s, (θ * μ0 / a) * (1 - Real.exp (-a * u))) + θ * μ0 * s := by
      intro s hs
      have hderiv : ∀ u ∈ uIcc 0 s,
          HasDerivAt (fun x ↦ x + Real.exp (-a * x) / a) (1 - Real.exp (-a * u)) u := by
        intro u _
        have hexp_d : HasDerivAt (fun x ↦ Real.exp (-a * x) / a) (-Real.exp (-a * u)) u := by
          have h1 : HasDerivAt (fun x ↦ -a * x) (-a) u := by
            simpa using (hasDerivAt_id u).const_mul (-a)
          have h2 := h1.exp.div_const a
          have hsimp : Real.exp (-a * u) * -a / a = -Real.exp (-a * u) := by
            field_simp [ha]
          rwa [hsimp] at h2
        have hsum := (hasDerivAt_id u).add hexp_d
        have hfn : ((id : ℝ → ℝ) + fun x ↦ Real.exp (-a * x) / a) =
            fun x ↦ x + Real.exp (-a * x) / a := rfl
        have hval : 1 + -Real.exp (-a * u) = 1 - Real.exp (-a * u) := by ring
        rw [hfn, hval] at hsum
        exact hsum
      have hint_u : IntervalIntegrable (fun u ↦ 1 - Real.exp (-a * u)) volume 0 s :=
        (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
          |>.intervalIntegrable 0 s
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hs.1,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_u]
      simp only [zero_add, neg_mul, mul_zero, Real.exp_zero]
      field_simp [ha]; ring
    have hg_int : IntegrableOn (fun u ↦ (θ * μ0 / a) * (1 - Real.exp (-a * u))) (Ioc 0 t) :=
      (continuous_const.mul (continuous_const.sub
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).integrableOn_Ioc
    have hv := variationOfConstants_linear_integral_eq ht hg_int hlin_int hs_sol
    simpa using hv.symm
  have hΛ_res : monotoneExpResidual a (fun s ↦ integratedIntensity lam s ω) t =
      intensityWeightedIntegral (fun u ↦ Real.exp (-a * (t - u))) lam t ω := by
    have hsol_Λ : ∀ s ∈ Icc 0 t,
        intensityWeightedIntegral (fun u ↦ Real.exp (-a * (s - u))) lam s ω =
          0 - a * (∫ u in Ioc 0 s,
            intensityWeightedIntegral (fun v ↦ Real.exp (-a * (u - v))) lam u ω) +
          integratedIntensity lam s ω := by
      intro s hs
      rw [intensityWeightedIntegral_apply]
      have hfactor : ∀ u, ∫ v in Ioc 0 u, Real.exp (-a * (u - v)) * lam v ω =
          Real.exp (-a * u) * ∫ v in Ioc 0 u, Real.exp (a * v) * lam v ω := by
        intro u
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
        have hexp : Real.exp (-a * u) * Real.exp (a * v) = Real.exp (-a * (u - v)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc Real.exp (-a * (u - v)) * lam v ω
            = (Real.exp (-a * u) * Real.exp (a * v)) * lam v ω := by rw [hexp]
          _ = Real.exp (-a * u) * (Real.exp (a * v) * lam v ω) := by ring
      let G : ℝ → ℝ := fun u ↦ ∫ v in (0 : ℝ)..u, Real.exp (a * v) * lam v ω
      have hlam_s : IntegrableOn (fun v ↦ Real.exp (a * v) * lam v ω) (Ioc 0 s) := by
        have hexp_c : ContinuousOn (fun v ↦ Real.exp (a * v)) (Icc 0 s) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hexp_c
        refine (hlam_int.mono_set (Ioc_subset_Ioc_right hs.2)).bdd_mul (c := C)
          (hexp_c.mono Ioc_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioc) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
        exact hC v ⟨hv.1.le, hv.2⟩
      have hlam_ivl : IntervalIntegrable (fun v ↦ Real.exp (a * v) * lam v ω) volume 0 s :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mpr hlam_s
      have hG_ac : AbsolutelyContinuousOnInterval G 0 s :=
        hlam_ivl.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
      have hE_ac : AbsolutelyContinuousOnInterval (fun u ↦ Real.exp (-a * u)) 0 s := by
        let C_lip : ℝ≥0 := ⟨|a| * Real.exp (|a| * s), by positivity⟩
        have hdiff : Differentiable ℝ (fun u ↦ Real.exp (-a * u)) :=
          Real.differentiable_exp.comp (differentiable_const _ |>.mul differentiable_id)
        have hlip : ∀ u ∈ Icc 0 s,
            ‖deriv (fun x ↦ Real.exp (-a * x)) u‖ ≤ (C_lip : ℝ) := by
          intro u hu
          have hd : HasDerivAt (fun x ↦ Real.exp (-a * x)) (-a * Real.exp (-a * u)) u := by
            have h1 : HasDerivAt (fun x ↦ -a * x) (-a) u := by
              simpa using (hasDerivAt_id u).const_mul (-a)
            simpa [mul_comm] using h1.exp
          rw [hd.deriv, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg a)
          calc -a * u ≤ |-a * u| := le_abs_self _
            _ = |a| * |u| := by rw [abs_mul, abs_neg]
            _ ≤ |a| * s := by
              rw [abs_of_nonneg hu.1]
              exact mul_le_mul_of_nonneg_left hu.2 (abs_nonneg a)
        have hmvt : LipschitzOnWith C_lip (fun u ↦ Real.exp (-a * u)) (uIcc 0 s) :=
          Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun u _ ↦ hdiff.differentiableAt)
            (fun u hu ↦ by
              rw [← NNReal.coe_le_coe, coe_nnNorm]
              exact hlip u (by rwa [uIcc_of_le hs.1] at hu))
            (convex_uIcc 0 s)
        exact hmvt.absolutelyContinuousOnInterval
      have hG_d : ∀ᵐ u, u ∈ uIoc 0 s → HasDerivAt G (Real.exp (a * u) * lam u ω) u := by
        filter_upwards [hlam_ivl.ae_hasDerivAt_integral] with u hu hmem
        exact hu (Ioc_subset_Icc_self hmem) 0 left_mem_uIcc
      have hE_d : ∀ᵐ u, u ∈ uIoc 0 s →
          HasDerivAt (fun x ↦ Real.exp (-a * x)) (-a * Real.exp (-a * u)) u := by
        refine ae_of_all _ fun u _ ↦ ?_
        have h1 : HasDerivAt (fun x ↦ -a * x) (-a) u := by
          simpa using (hasDerivAt_id u).const_mul (-a)
        simpa [mul_comm] using h1.exp
      have hibp := hE_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hG_ac hE_d hG_d
      have hprod_simp : ∫ u in (0 : ℝ)..s, Real.exp (-a * u) * (Real.exp (a * u) * lam u ω) =
          integratedIntensity lam s ω := by
        rw [intervalIntegral.integral_of_le hs.1, integratedIntensity_apply]
        refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
        rw [← mul_assoc, ← Real.exp_add]; simp
      rw [hprod_simp] at hibp
      simp only [G, intervalIntegral.integral_same, mul_zero, sub_zero] at hibp
      have ha_int : -a * (∫ u in Ioc 0 s,
          intensityWeightedIntegral (fun v ↦ Real.exp (-a * (u - v))) lam u ω) =
          ∫ u in (0 : ℝ)..s, (-a * Real.exp (-a * u)) *
            (∫ v in (0 : ℝ)..u, Real.exp (a * v) * lam v ω) := by
        rw [intervalIntegral.integral_of_le hs.1, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
        rw [intensityWeightedIntegral_apply, hfactor u, intervalIntegral.integral_of_le hu.1.le]
        ring
      have hGs : Real.exp (-a * s) * (∫ v in (0 : ℝ)..s, Real.exp (a * v) * lam v ω) =
          ∫ v in Ioc 0 s, Real.exp (-a * (s - v)) * lam v ω := by
        rw [hfactor s, intervalIntegral.integral_of_le hs.1]
      linarith [hibp, ha_int, hGs]
    have hw_int : IntegrableOn
        (fun u ↦ intensityWeightedIntegral (fun v ↦ Real.exp (-a * (u - v))) lam u ω)
        (Ioc 0 t) := by
      have hw_cont : ContinuousOn
          (fun u ↦ Real.exp (-a * u) * ∫ v in Ioc 0 u, Real.exp (a * v) * lam v ω)
          (Icc 0 t) := by
        have hlam_t : IntegrableOn (fun v ↦ Real.exp (a * v) * lam v ω) (Icc 0 t) := by
          rw [integrableOn_Icc_iff_integrableOn_Ioc]
          have hexp_c : ContinuousOn (fun v ↦ Real.exp (a * v)) (Icc 0 t) :=
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
          obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hexp_c
          refine hlam_int.bdd_mul (c := C)
            (hexp_c.mono Ioc_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioc) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
          exact hC v ⟨hv.1.le, hv.2⟩
        exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
          (intervalIntegral.continuousOn_primitive hlam_t)
      refine (hw_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun ?_
        measurableSet_Ioc
      intro u _
      dsimp only
      rw [intensityWeightedIntegral_apply, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hv := variationOfConstants_linear_integral_eq ht hw_int hΛ_int hsol_Λ
    simpa using hv.symm
  have hM_res : monotoneExpResidual a
      (fun s ↦ compensatedCount (seqCountingProcess τ) lam s ω) t =
      martingaleStieltjesIntegral (fun u ↦ Real.exp (-a * (t - u))) τ lam t ω := by
    have hsub_eq : (fun s ↦ compensatedCount (seqCountingProcess τ) lam s ω) =
        fun s ↦ seqCountingProcess τ s ω + (-1) * integratedIntensity lam s ω := by
      ext s; rw [compensatedCount_apply]; ring
    have hΛ_neg_int : IntegrableOn
        (fun s ↦ Real.exp (-a * (t - s)) * ((-1) * integratedIntensity lam s ω)) (Ioc 0 t) := by
      have heq_neg : (fun s ↦ Real.exp (-a * (t - s)) * ((-1) * integratedIntensity lam s ω)) =
          fun s ↦ (-1) * (Real.exp (-a * (t - s)) * integratedIntensity lam s ω) :=
        funext fun _ ↦ by ring
      rw [heq_neg]; exact (hexp_bdd _ hΛ_int).const_mul (-1)
    rw [hsub_eq, monotoneExpResidual_add a (hexp_bdd _ hN_int) hΛ_neg_int,
      monotoneExpResidual_const_mul,
      ← countingStieltjesIntegral_exp_eq_monotoneExpResidual a hτ hτ0 t,
      hΛ_res, martingaleStieltjesIntegral_apply]
    ring
  have hF_res : monotoneExpResidual a F t =
      (θ * μ0 / a) * (1 - Real.exp (-a * t)) +
      κ * martingaleStieltjesIntegral (fun u ↦ Real.exp (-a * (t - u))) τ lam t ω +
      κ * monotoneExpResidual a (fun u ↦ H u ω) t := by
    let F12 : ℝ → ℝ := fun s ↦
      θ * μ0 * s + κ * compensatedCount (seqCountingProcess τ) lam s ω
    have hF_split : F = fun s ↦ F12 s + κ * H s ω := rfl
    have hM_k_int : IntegrableOn
        (fun s ↦ Real.exp (-a * (t - s)) * (κ * compensatedCount (seqCountingProcess τ) lam s ω))
        (Ioc 0 t) :=
      hexp_bdd (fun s ↦ κ * compensatedCount (seqCountingProcess τ) lam s ω) (hM_int.const_mul κ)
    have hH_k_int : IntegrableOn
        (fun s ↦ Real.exp (-a * (t - s)) * (κ * H s ω)) (Ioc 0 t) :=
      hexp_bdd (fun s ↦ κ * H s ω) (hH_int.const_mul κ)
    have hF12_int : IntegrableOn (fun s ↦ Real.exp (-a * (t - s)) * F12 s) (Ioc 0 t) :=
      hexp_bdd F12 (hlin_int.add (hM_int.const_mul κ))
    rw [hF_split, monotoneExpResidual_add a hF12_int hH_k_int]
    dsimp only [F12]
    rw [monotoneExpResidual_add a (hexp_bdd _ hlin_int) hM_k_int, hdrift_res,
      monotoneExpResidual_const_mul, monotoneExpResidual_const_mul, hM_res]
  rw [hvoc, hF_res]
  ring

end VariationOfConstants

section ImpactTrajectoryBounds

/-- Pathwise bound on a resilient jump process driven by nondecreasing total impact processes
`JPlus, JMinus` with `JPlus 0 = JMinus 0 = 0` and
`JPlus u + JMinus u ≤ ((1 - η) / 2) * max UA UB * (NPlus + NMinus + HPlus + HMinus)`
(`\label{EQN:market_making_bound_resilient_part}`, `main.tex` Eq. 1705 & line 1709). -/
theorem resilientTrajectory_abs_le {D JPlus JMinus : ℝ → ℝ}
    {NPlus NMinus HPlus HMinus UA UB r η d u : ℝ}
    (hr : 0 < r) (hu : 0 ≤ u)
    (hD_int : IntegrableOn D (Ioc 0 u))
    (hJp0 : JPlus 0 = 0) (hJm0 : JMinus 0 = 0)
    (hJp_mono : MonotoneOn JPlus (Icc 0 u)) (hJm_mono : MonotoneOn JMinus (Icc 0 u))
    (hJ_tot : JPlus u + JMinus u ≤
      ((1 - η) / 2) * max UA UB * (NPlus + NMinus + HPlus + HMinus))
    (hD_sol : ∀ s ∈ Icc 0 u, D s = d - r * (∫ v in Ioc 0 s, D v) + (JPlus s - JMinus s)) :
    |D u| ≤ Real.exp (-r * u) * |d| +
      ((1 - η) / 2) * max UA UB * (NPlus + NMinus + HPlus + HMinus) ∧
    |D u| ≤ |d| + ((1 - η) / 2) * max UA UB * (NPlus + NMinus + HPlus + HMinus) := by
  have hJp_int : IntegrableOn JPlus (Ioc 0 u) := by
    rw [← integrableOn_Icc_iff_integrableOn_Ioc]
    exact hJp_mono.integrableOn_isCompact isCompact_Icc
  have hJm_int : IntegrableOn JMinus (Ioc 0 u) := by
    rw [← integrableOn_Icc_iff_integrableOn_Ioc]
    exact hJm_mono.integrableOn_isCompact isCompact_Icc
  have hvoc : D u = Real.exp (-r * u) * d +
      monotoneExpResidual r (fun s ↦ JPlus s - JMinus s) u :=
    variationOfConstants_linear_integral_eq (F := fun s ↦ JPlus s - JMinus s) hu hD_int
      (hJp_int.sub hJm_int) hD_sol
  have hexp_p := integrableOn_exp_mul_of_monoOn r hJp_mono
  have hexp_m := integrableOn_exp_mul_of_monoOn r hJm_mono
  have hexp_m_neg : IntegrableOn (fun s ↦ Real.exp (-r * (u - s)) * ((-1) * JMinus s))
      (Ioc 0 u) := by
    have heq_m : (fun s ↦ Real.exp (-r * (u - s)) * ((-1) * JMinus s)) =
        fun s ↦ (-1) * (Real.exp (-r * (u - s)) * JMinus s) := funext fun _ ↦ by ring
    rw [heq_m]; exact hexp_m.const_mul (-1)
  have hsub_res : monotoneExpResidual r (fun s ↦ JPlus s - JMinus s) u =
      monotoneExpResidual r JPlus u - monotoneExpResidual r JMinus u := by
    have heq : (fun s ↦ JPlus s - JMinus s) = fun s ↦ JPlus s + (-1) * JMinus s :=
      funext fun _ ↦ by ring
    rw [heq, monotoneExpResidual_add r hexp_p hexp_m_neg, monotoneExpResidual_const_mul]
    ring
  have hp_nn := monotoneExpResidual_nonneg hr.le hu (hJp0.symm ▸ le_rfl) hJp_mono
  have hp_le := monotoneExpResidual_le hr.le hu (hJp0.symm ▸ le_rfl) hJp_mono
  have hm_nn := monotoneExpResidual_nonneg hr.le hu (hJm0.symm ▸ le_rfl) hJm_mono
  have hm_le := monotoneExpResidual_le hr.le hu (hJm0.symm ▸ le_rfl) hJm_mono
  have habs_res : |monotoneExpResidual r (fun s ↦ JPlus s - JMinus s) u| ≤
      JPlus u + JMinus u := by
    rw [hsub_res, abs_le]
    have hJp_u_nn : 0 ≤ JPlus u := hJp0 ▸ hJp_mono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
    have hJm_u_nn : 0 ≤ JMinus u := hJm0 ▸ hJm_mono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
    constructor <;> linarith
  have h1 : |D u| ≤ Real.exp (-r * u) * |d| +
      ((1 - η) / 2) * max UA UB * (NPlus + NMinus + HPlus + HMinus) := by
    rw [hvoc]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    linarith [habs_res.trans hJ_tot]
  refine ⟨h1, h1.trans ?_⟩
  have hexp_le : Real.exp (-r * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  linarith [mul_le_mul_of_nonneg_right hexp_le (abs_nonneg d)]

/-- Pathwise bound on the spread `S_u` (`\label{EQN:market_making_bound_spread}`, `main.tex`
Eq. 1716 & line 1721): if `S_s - δ = (s0 - δ) - ρ ∫_0^s (S_v - δ) dv + J_S(s)` with nondecreasing
`J_S` (`J_S 0 = 0`, `J_S u ≤ max UA UB * (NPlus + NMinus + HPlus + HMinus)`), then `δ ≤ S u`
(when `δ ≤ s0`) and `S u ≤ δ + e^{-ρ u} (s0 - δ) + max UA UB * (...)`. -/
theorem spreadTrajectory_le {S JS : ℝ → ℝ}
    {NPlus NMinus HPlus HMinus UA UB ρ δ s0 u : ℝ}
    (hρ : 0 < ρ) (hs0 : δ ≤ s0) (hu : 0 ≤ u)
    (hS_int : IntegrableOn S (Ioc 0 u))
    (hJS0 : JS 0 = 0) (hJS_mono : MonotoneOn JS (Icc 0 u))
    (hJS_tot : JS u ≤ max UA UB * (NPlus + NMinus + HPlus + HMinus))
    (hS_sol : ∀ v ∈ Icc 0 u, S v = s0 - ρ * (∫ w in Ioc 0 v, (S w - δ)) + JS v) :
    δ ≤ S u ∧
    S u ≤ δ + Real.exp (-ρ * u) * (s0 - δ) +
      max UA UB * (NPlus + NMinus + HPlus + HMinus) ∧
    S u ≤ s0 + max UA UB * (NPlus + NMinus + HPlus + HMinus) := by
  let S_cent : ℝ → ℝ := fun v ↦ S v - δ
  have hSc_int : IntegrableOn S_cent (Ioc 0 u) :=
    hS_int.sub (integrableOn_const (hs := measure_Ioc_lt_top.ne))
  have hJS_int : IntegrableOn JS (Ioc 0 u) := by
    rw [← integrableOn_Icc_iff_integrableOn_Ioc]
    exact hJS_mono.integrableOn_isCompact isCompact_Icc
  have hSc_sol : ∀ v ∈ Icc 0 u, S_cent v = (s0 - δ) - ρ * (∫ w in Ioc 0 v, S_cent w) + JS v := by
    intro v hv
    dsimp only [S_cent]
    linarith [hS_sol v hv]
  have hvoc := variationOfConstants_linear_integral_eq hu hSc_int hJS_int hSc_sol
  have hres_nn := monotoneExpResidual_nonneg hρ.le hu (hJS0.symm ▸ le_rfl) hJS_mono
  have hres_le := monotoneExpResidual_le hρ.le hu (hJS0.symm ▸ le_rfl) hJS_mono
  have hSu_eq : S u = δ + Real.exp (-ρ * u) * (s0 - δ) + monotoneExpResidual ρ JS u := by
    dsimp only [S_cent] at hvoc; linarith
  have hδ_le : δ ≤ S u := by
    rw [hSu_eq]
    have hexp_nn : 0 ≤ Real.exp (-ρ * u) * (s0 - δ) :=
      mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr hs0)
    linarith
  have hSu_1 : S u ≤ δ + Real.exp (-ρ * u) * (s0 - δ) +
      max UA UB * (NPlus + NMinus + HPlus + HMinus) := by
    rw [hSu_eq]; linarith [hres_le.trans hJS_tot]
  have hSu_2 : S u ≤ s0 + max UA UB * (NPlus + NMinus + HPlus + HMinus) := by
    have hexp_le : Real.exp (-ρ * u) * (s0 - δ) ≤ 1 * (s0 - δ) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith)) (sub_nonneg.mpr hs0)
    linarith
  exact ⟨hδ_le, hSu_1, hSu_2⟩

/-- Pathwise bound on the mid-price `|P_u|` (`\label{EQN:market_making_bound_mid_price}`,
`main.tex` Eq. 5 & Eq. 1728): integrating `dP_t = dD_t + dJ_{perm}(t)` from `(P_0, D_0) = (p, d)`
gives `P_u = p - d + D_u + J_{perm}(u)`, whence
`|P_u| ≤ |p| + |d| + |D_u| + (η / 2) * max UA UB * (NPlus + NMinus + HPlus + HMinus)`. -/
theorem midPriceTrajectory_abs_le {Pu Du p d JP : ℝ}
    {NPlus NMinus HPlus HMinus UA UB η : ℝ}
    (hP_eq : Pu = p - d + Du + JP)
    (hJP : |JP| ≤ (η / 2) * max UA UB * (NPlus + NMinus + HPlus + HMinus)) :
    |Pu| ≤ |p| + |d| + |Du| + (η / 2) * max UA UB * (NPlus + NMinus + HPlus + HMinus) := by
  rw [hP_eq]
  have h1 : |p - d + Du + JP| ≤ |p - d| + |Du| + |JP| := by
    calc |p - d + Du + JP| ≤ |p - d + Du| + |JP| := abs_add_le _ _
      _ ≤ |p - d| + |Du| + |JP| := by linarith [abs_add_le (p - d) Du]
  have h2 : |p - d| ≤ |p| + |d| := abs_sub p d
  linarith

end ImpactTrajectoryBounds

end Papers.arxiv_2511_02518
