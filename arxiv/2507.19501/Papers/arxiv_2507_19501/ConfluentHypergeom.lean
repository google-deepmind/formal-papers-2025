module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Dwivedi, Juan Carlos Cortés, "On the
   dual valued generalized hypergeometric function and its special cases", arXiv:2507.19501
   (v1), https://arxiv.org/abs/2507.19501. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2507_19501.GeneralizedHypergeomIntegral

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Elementary Special Cases and Dual Confluent Hypergeometric Function
Section 7 (`Special Cases`, TeX L541–632) of Dwivedi and Cortés (`arXiv:2507.19501v1`).
## Main declarations
* Elementary special cases (TeX L544–567): `dualHypergeom_zero_zero`, `dualHypergeom_one_zero`
  (Eq. (7.1)), `dualHypergeom_two_one_arcsin`, `dualHypergeom_two_one_arctan`,
  `dualHypergeom_two_one_log_one_add`, `dualHypergeom_two_one_log_ratio`,
  `dualHypergeom_two_one_neg_nat` in `Papers.«arxiv-2507.19501»`.
* Dual confluent function `Papers.«arxiv-2507.19501».dualConfluent` (Eq. (7.2), L554, L576–608):
  `dualConfluent_absConv`, `dualConfluent_ode`, `dualConfluent_kummer_transform`, 6 differential
  formulas (`iteratedDualDeriv_*`), 3 contiguous relations (`dualConfluent_contig_one`–`three`),
  and 5 integral representations (`dualConfluent_eq_integral_*`).
* Theorem 7.1 (Eqs. (7.22)–(7.25), L611–632): `isDualAntiderivOn_dualConfluent`,
  `isDualAntiderivOn_rpow_b_mul_dualConfluent`, `isDualAntiderivOn_rpow_a_mul_dualConfluent`,
  `isDualAntiderivOn_exp_neg_mul_dualConfluent`.
## Source correspondence
* Source: Section 7 (`Special Cases`, `arXiv:2507.19501v1`, TeX L541–632); see `README.md` for
  formalization notes on the third integral representation. -/

public section

namespace Papers.arxiv_2507_19501
open Real TrivSqZeroExt Filter MeasureTheory Polynomial Set
open scoped DualNumber Nat Topology BigOperators
/-! ### 1. Shared Analytical and Dual-Calculus Helpers -/
private lemma inl_inv_eq (r : ℝ) : (inl r : DualNumber ℝ)⁻¹ = inl (r⁻¹) := by ext <;> simp
private lemma ne_neg_nat_of_pos {b : ℝ} (hb : 0 < b) (m : ℕ) : b ≠ -(m : ℝ) := by linarith
private lemma eval_ascPochhammer_succ_left (z : DualNumber ℝ) (k : ℕ) :
    z * (ascPochhammer (DualNumber ℝ) k).eval (z + 1) =
      (ascPochhammer (DualNumber ℝ) k).eval z * (z + (k : DualNumber ℝ)) := by
  have h1 := congrArg (Polynomial.eval z) (ascPochhammer_succ_left (DualNumber ℝ) k)
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_one] at h1; rw [← h1, ascPochhammer_succ_eval]
private lemma inl_nat_mul_inv (n : ℕ) (hn : (n : ℝ) ≠ 0) :
    (n : DualNumber ℝ) * inl ((n : ℝ)⁻¹) = 1 := by
  rw [← TrivSqZeroExt.inl_natCast, ← inl_mul, mul_inv_cancel₀ hn, inl_one]
private lemma dualAscPochhammer_fst_ne_zero {b : DualNumber ℝ} (hb : ∀ m : ℕ, b.fst ≠ -(m : ℝ))
    (k : ℕ) : ((ascPochhammer (DualNumber ℝ) k).eval b).fst ≠ 0 := by
  rw [dualAscPochhammer_fst, ne_eq, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨m, _, hm⟩; exact hb m (by linarith)
private lemma hb_add_nat {b : DualNumber ℝ} (hb : ∀ m : ℕ, b.fst ≠ -(m : ℝ)) (k m : ℕ) :
    (b + (k : DualNumber ℝ)).fst ≠ -(m : ℝ) := fun h ↦
  hb (k + m) (by simp only [dual_fst_add, fst_natCast] at h; push_cast; linarith)
private lemma hb_of_sub_nat {b : DualNumber ℝ} {k : ℕ}
    (hb : ∀ m : ℕ, (b - (k : DualNumber ℝ)).fst ≠ -(m : ℝ)) (m : ℕ) : b.fst ≠ -(m : ℝ) :=
  fun h ↦ hb (k + m) (by simp only [dual_fst_sub, fst_natCast]; push_cast; linarith)
private lemma fst_finset_prod' {ι : Type*} (s : Finset ι) (f : ι → DualNumber ℝ) :
    (∏ i ∈ s, f i).fst = ∏ i ∈ s, (f i).fst := by
  classical induction s using Finset.induction_on with
  | empty => simp | @insert a s ha ih => simp [ha, ih, fst_mul]
private lemma isDualPowerSeriesConvOn_inv_factorial (R : ℝ) :
    IsDualPowerSeriesConvOn (fun k : ℕ ↦ inl ((k ! : ℝ)⁻¹)) R := fun r _ _ ↦
  ⟨(Real.summable_pow_div_factorial r).congr fun k ↦ by
    simp [abs_of_nonneg (show (0 : ℝ) ≤ (k ! : ℝ)⁻¹ by positivity), div_eq_mul_inv, mul_comm],
    by simp⟩
private lemma dualPowerSeries_inv_factorial (x : DualNumber ℝ) :
    dualPowerSeries (fun k : ℕ ↦ inl ((k ! : ℝ)⁻¹)) x = dualExp x := by
  have hexp : ∑' k : ℕ, x.fst ^ k / (k ! : ℝ) = Real.exp x.fst := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    exact tsum_congr fun k ↦ by simp [div_eq_mul_inv, mul_comm]
  apply TrivSqZeroExt.ext
  · simp only [dualPowerSeries_fst, dual_fst_mul, fst_inl, dual_fst_pow, dualExp_fst, ← hexp]
    exact tsum_congr fun k ↦ by ring
  · rw [dualPowerSeries_snd, dualExp_snd,
      ((isDualPowerSeriesConvOn_inv_factorial (dualAbs x + 1)).summable_terms
        (x := x) (by linarith)).2.tsum_eq_zero_add, ← hexp, ← tsum_mul_right]
    simp only [dual_snd_mul, fst_inl, snd_inl, dual_fst_pow, dual_snd_pow, Nat.cast_zero,
      zero_mul, mul_zero, add_zero, zero_add, Nat.add_sub_cancel]
    refine tsum_congr fun m ↦ ?_; have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]; field_simp [hm1]
private lemma dualLift_eq_of_hasDerivAt_Ioo {f g f' : ℝ → ℝ}
    (hf : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (f' t) t)
    (hg : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt g (f' t) t) (h0 : f 0 = g 0)
    {x : DualNumber ℝ} (hx : dualAbs x < 1) : dualLift f x = dualLift g x := by
  have hev : f =ᶠ[𝓝 x.fst] g := Filter.eventually_of_mem
    (isOpen_Ioo.mem_nhds (abs_lt.mp (dualAbs_def x ▸ hx)))
    (isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo (-1 : ℝ) 1).isPreconnected
      (fun t ht ↦ (hf t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hg t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by rw [(hf t ht).deriv, (hg t ht).deriv]) ⟨by norm_num, by norm_num⟩ h0)
  ext <;> simp only [dualLift_fst, dualLift_snd, hev.self_of_nhds, hev.deriv_eq]
private lemma hasDerivAt_real_powerSeries_of_dual {c : ℕ → ℝ} {R : ℝ}
    (hc : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun k : ℕ ↦ |c k| * r ^ k)) {t : ℝ} (ht : |t| < R) :
    HasDerivAt (fun s : ℝ ↦ ∑' k : ℕ, c k * s ^ k) (∑' k : ℕ, c k * ((k : ℝ) * t ^ (k - 1))) t := by
  have hconv : IsDualPowerSeriesConvOn (fun k : ℕ ↦ inl (c k)) R :=
    fun r hr0 hrR ↦ ⟨by simpa using hc r hr0 hrR, by simp⟩
  obtain ⟨⟨u, _, hu, _, _, hfib⟩, hd⟩ := isDualDiffAt_and_dualDeriv_dualPowerSeries hconv
    (x := inl t + inr 1) (by simpa only [dualAbs_def, dual_fst_add, fst_inl, fst_inr, add_zero]
      using ht)
  simp only [dual_fst_add, fst_inl, fst_inr, add_zero, dual_snd_add, snd_inl, snd_inr,
    zero_add] at hu hfib hd
  have hsum : Summable (fun k : ℕ ↦ c k * ((k : ℝ) * t ^ (k - 1))) := by
    have hsum' : Summable (fun m : ℕ ↦ c (m + 1) * ((m + 1 : ℕ) : ℝ) * t ^ m) :=
      Summable.of_norm (by simpa [Real.norm_eq_abs, abs_mul, abs_pow] using
        (hconv.shift_deriv (|t|) (abs_nonneg t) ht).1)
    rw [← summable_nat_add_iff 1]; exact hsum'.congr fun m ↦ by simp only [Nat.add_sub_cancel]; ring
  have hdu_val : deriv u t = ∑' k : ℕ, c k * ((k : ℝ) * t ^ (k - 1)) := by
    have h2 := congrArg fst hd
    simp only [dualDeriv_fst, dual_fst_add, fst_inl, fst_inr, add_zero, dual_snd_add, snd_inl,
      snd_inr, zero_add, dualPowerSeries_fst, dual_fst_mul, dual_fst_pow] at h2
    rw [Filter.EventuallyEq.deriv_eq (hfib.mono fun s hs ↦ by
      simpa [dualPowerSeries_fst] using (congrArg fst hs).symm), hsum.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]; rw [h2]
    exact tsum_congr fun m ↦ by simp only [Nat.add_sub_cancel]; ring
  exact hdu_val ▸ (hu.self_of_nhds.hasDerivAt).congr_of_eventuallyEq
    (hfib.mono fun s hs ↦ by simpa [dualPowerSeries_fst] using congrArg fst hs)
private lemma dual_eq_at_zero_fst_of_dualDeriv_eq_zero {F : DualNumber ℝ → DualNumber ℝ}
    (hF : ∀ y : DualNumber ℝ, dualAbs y < 1 → IsDualDiffAt F y ∧ dualDeriv F y = 0)
    {x : DualNumber ℝ} (hx : dualAbs x < 1) : F x = F (inr x.snd) := by
  have hx1 : x.fst ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp (dualAbs_def x ▸ hx)
  have hfib : ∀ t ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ (fun s ↦ (F (inl s + inr x.snd)).fst) t ∧
      deriv (fun s ↦ (F (inl s + inr x.snd)).fst) t = 0 ∧
      DifferentiableAt ℝ (fun s ↦ (F (inl s + inr x.snd)).snd) t ∧
      deriv (fun s ↦ (F (inl s + inr x.snd)).snd) t = 0 := fun t ht ↦ by
    obtain ⟨⟨u, v, hu, hu', hv, hFG⟩, hd0⟩ := hF (y := inl t + inr x.snd)
      (by simpa only [dualAbs_def, dual_fst_add, fst_inl, fst_inr, add_zero] using abs_lt.mpr ht)
    simp only [dual_fst_add, fst_inl, fst_inr, add_zero, dual_snd_add, snd_inl, snd_inr,
      zero_add] at hu hu' hv hFG hd0
    exact ⟨(hu.self_of_nhds).congr_of_eventuallyEq
        (hFG.mono fun s hs ↦ by simpa using congrArg fst hs),
      by simpa [dualDeriv_fst] using congrArg fst hd0,
      (hv.add (hu'.const_mul x.snd)).congr_of_eventuallyEq
        (hFG.mono fun s hs ↦ by simpa using congrArg snd hs),
      by simpa [dualDeriv_snd] using congrArg snd hd0⟩
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [dual_eq_inl_add_inr x, TrivSqZeroExt.ext
    (isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-1 : ℝ) 1).isPreconnected
      (fun t ht ↦ (hfib t ht).1.differentiableWithinAt) (fun t ht ↦ (hfib t ht).2.1) hx1 h0)
    (isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-1 : ℝ) 1).isPreconnected
      (fun t ht ↦ (hfib t ht).2.2.1.differentiableWithinAt) (fun t ht ↦ (hfib t ht).2.2.2) hx1 h0)]
  simp
private lemma isDualDiffAt_dualExp (x : DualNumber ℝ) : IsDualDiffAt dualExp x := by
  rw [isDualDiffAt_congr_eventuallyEq (G := dualLift Real.exp)
    (Filter.Eventually.of_forall fun _ ↦ (dualLift_exp_eq _).symm)]
  exact isDualDiffAt_dualLift (Filter.Eventually.of_forall fun _ ↦ Real.differentiableAt_exp)
    (by rw [Real.deriv_exp]; exact Real.differentiableAt_exp)
private lemma isDualDiffAt_and_dualDeriv_dualPowDual {c x : DualNumber ℝ} (hx : 0 < x.fst) :
    IsDualDiffAt (fun y ↦ dualPowDual y c) x ∧
      dualDeriv (fun y ↦ dualPowDual y c) x = c * dualPowDual x (c - 1) := by
  have hpos : ∀ᶠ t in 𝓝 x.fst, 0 < t := Ioi_mem_nhds hx
  have hcongr : ∀ᶠ t in 𝓝 x.fst, dualPowDual (inl t + inr x.snd) c =
      dualLift Real.exp (c * dualLift Real.log (inl t + inr x.snd)) := hpos.mono fun t ht ↦ by
    rw [dualPowDual_eq_dualExp (by simpa using ht), dualLift_exp_eq, dualLift_log_eq]
  have hlog := isDualDiffAt_dualLift (hpos.mono fun _ ht ↦ Real.differentiableAt_log ht.ne')
    (((differentiableAt_id : DifferentiableAt ℝ id x.fst).inv hx.ne').congr_of_eventuallyEq
      (Filter.Eventually.of_forall Real.deriv_log))
  have hexp_d : DifferentiableAt ℝ (deriv Real.exp) (c * dualLift Real.log x).fst := by
    rw [Real.deriv_exp]; exact Real.differentiableAt_exp
  have hmul_d : dualDeriv (fun y ↦ c * dualLift Real.log y) x = c * x⁻¹ := by
    rw [dualDeriv_mul (isDualDiffAt_const c x) hlog, dualDeriv_const, zero_mul, zero_add,
      ← dualDeriv_congr (fun y ↦ (dualLift_log_eq y).symm) x, dualDeriv_dualLog hx]
  have hdiff : IsDualDiffAt (fun y ↦ dualPowDual y c) x := by
    rw [isDualDiffAt_congr_eventuallyEq
      (G := fun y ↦ dualLift Real.exp (c * dualLift Real.log y)) hcongr]
    exact ((isDualDiffAt_const c x).mul hlog).comp_dualLift
      (Filter.Eventually.of_forall fun _ ↦ Real.differentiableAt_exp) hexp_d
  refine ⟨hdiff, ?_⟩
  rw [dualDeriv_congr_eventuallyEq (G := fun y ↦ dualLift Real.exp (c * dualLift Real.log y))
      hcongr, dualDeriv_comp_dualLift ((isDualDiffAt_const c x).mul hlog)
      (Filter.Eventually.of_forall fun _ ↦ Real.differentiableAt_exp) hexp_d,
    Real.deriv_exp, dualLift_exp_eq, dualLift_log_eq, ← dualPowDual_eq_dualExp hx, hmul_d,
    show x⁻¹ = dualPowDual x (-1) by
      rw [dualPowDual_eq_dualExp hx, neg_one_mul, dualExp_neg, dualExp_dualLog hx],
    ← mul_assoc, mul_comm (dualPowDual x c) c, mul_assoc]
  simp only [dualPowDual_eq_dualExp hx, ← dualExp_add]; congr 2; ring
private lemma isDualDiffAt_dualPowDual {c x : DualNumber ℝ} (hx : 0 < x.fst) :
    IsDualDiffAt (fun y ↦ dualPowDual y c) x := (isDualDiffAt_and_dualDeriv_dualPowDual hx).1
private lemma dualDeriv_dualPowDual {c x : DualNumber ℝ} (hx : 0 < x.fst) :
    dualDeriv (fun y ↦ dualPowDual y c) x = c * dualPowDual x (c - 1) :=
  (isDualDiffAt_and_dualDeriv_dualPowDual hx).2
private lemma dualPowDual_add_exp {x : DualNumber ℝ} (hx : 0 < x.fst) (c d : DualNumber ℝ) :
    dualPowDual x c * dualPowDual x d = dualPowDual x (c + d) := by
  rw [dualPowDual_eq_dualExp hx, dualPowDual_eq_dualExp hx, dualPowDual_eq_dualExp hx,
    ← dualExp_add, add_mul]
private lemma dualPowDual_one_exp {x : DualNumber ℝ} (hx : 0 < x.fst) : dualPowDual x 1 = x := by
  rw [dualPowDual_eq_dualExp hx, one_mul, dualExp_dualLog hx]
private lemma dual_comp_affine_diff (a b : ℝ) {F : DualNumber ℝ → DualNumber ℝ} {x : DualNumber ℝ}
    (hF : IsDualDiffAt F (inl a * x + inl b)) : IsDualDiffAt (fun y ↦ F (inl a * y + inl b)) x ∧
      dualDeriv (fun y ↦ F (inl a * y + inl b)) x = inl a * dualDeriv F (inl a * x + inl b) := by
  rcases hF with ⟨u, v, hu, hu', hv, hFG⟩
  have hfst : (inl a * x + inl b).fst = a * x.fst + b := by simp
  have hsnd : (inl a * x + inl b).snd = a * x.snd := by simp
  rw [hfst] at hu hu' hv hFG; rw [hsnd] at hFG; let aff : ℝ → ℝ := fun s ↦ a * s + b
  have hpt : ∀ t : ℝ, inl a * (inl t + inr x.snd) + inl b = inl (aff t) + inr (a * x.snd) :=
    fun t ↦ by ext <;> simp [aff]
  have haff_d : ∀ s : ℝ, HasDerivAt aff a s := fun s ↦ by
    simpa [aff] using ((hasDerivAt_id s).const_mul a).add_const b
  have hdu_eq : deriv (fun s ↦ u (aff s)) =ᶠ[𝓝 x.fst] fun s ↦ a * deriv u (aff s) :=
    ((haff_d x.fst).continuousAt.eventually hu).mono fun t ht ↦ by
      simpa [Function.comp_def, mul_comm] using (ht.hasDerivAt.comp t (haff_d t)).deriv
  refine ⟨⟨fun s ↦ u (aff s), fun s ↦ v (aff s),
    ((haff_d x.fst).continuousAt.eventually hu).mono fun t ht ↦
      ht.comp t (haff_d t).differentiableAt,
    ((DifferentiableAt.comp (g := deriv u) (f := aff) x.fst hu'
      (haff_d x.fst).differentiableAt).const_mul a).congr_of_eventuallyEq hdu_eq,
    hv.comp x.fst (haff_d x.fst).differentiableAt,
    (((haff_d x.fst).continuousAt.eventually hFG).and hdu_eq).mono fun t ⟨h1, h2⟩ ↦ by
      dsimp only; rw [hpt t, h1, h2]; ext
      · simp
      · simp; ring⟩, ?_⟩
  have hda : DifferentiableAt ℝ (fun s ↦ (F (inl s + inr (a * x.snd))).fst) (aff x.fst) :=
    hu.self_of_nhds.congr_of_eventuallyEq (hFG.mono fun s hs ↦ by
      have h := congrArg fst hs; simpa only [dual_fst_add, fst_inl, fst_inr, add_zero] using h)
  have hdb : DifferentiableAt ℝ (fun s ↦ (F (inl s + inr (a * x.snd))).snd) (aff x.fst) :=
    (hv.add (hu'.const_mul (a * x.snd))).congr_of_eventuallyEq (hFG.mono fun s hs ↦ by
      have h := congrArg snd hs
      simpa only [dual_snd_add, snd_inl, snd_inr, zero_add, Pi.add_apply] using h)
  apply TrivSqZeroExt.ext
  · simp only [dualDeriv_fst, dual_fst_mul, fst_inl, hfst, hsnd, hpt]
    change deriv ((fun s ↦ (F (inl s + inr (a * x.snd))).fst) ∘ aff) x.fst = _
    rw [deriv_comp x.fst hda (haff_d x.fst).differentiableAt, (haff_d x.fst).deriv]; ring
  · simp only [dualDeriv_snd, dual_snd_mul, fst_inl, snd_inl, zero_mul, add_zero, hfst, hsnd, hpt]
    change deriv ((fun s ↦ (F (inl s + inr (a * x.snd))).snd) ∘ aff) x.fst = _
    rw [deriv_comp x.fst hdb (haff_d x.fst).differentiableAt, (haff_d x.fst).deriv]; ring
private lemma dual_comp_neg_diff {F : DualNumber ℝ → DualNumber ℝ} {x : DualNumber ℝ}
    (hF : IsDualDiffAt F (-x)) :
    IsDualDiffAt (fun y ↦ F (-y)) x ∧ dualDeriv (fun y ↦ F (-y)) x = -dualDeriv F (-x) := by
  have h1 : inl (-1 : ℝ) * x + inl 0 = -x := by ext <;> simp
  obtain ⟨hd1, hd2⟩ := dual_comp_affine_diff (-1) 0 (h1.symm ▸ hF)
  have h2 : (fun y : DualNumber ℝ ↦ F (inl (-1 : ℝ) * y + inl 0)) = fun y ↦ F (-y) :=
    funext fun y ↦ by congr 1; ext <;> simp
  rw [h1] at hd2; rw [h2] at hd1 hd2; exact ⟨hd1, by rw [hd2]; ext <;> simp⟩
private lemma iteratedDualDeriv_dualPowerSeries_comp_neg (r : ℕ) {c : ℕ → DualNumber ℝ}
    (hc : ∀ R : ℝ, IsDualPowerSeriesConvOn c R) (x : DualNumber ℝ) :
    iteratedDualDeriv r (fun y ↦ dualPowerSeries c (-y)) x =
      (-1 : DualNumber ℝ) ^ r * iteratedDualDeriv r (dualPowerSeries c) (-x) := by
  induction r generalizing c x with | zero => simp | succ r ihr =>
    have hconv_r : ∀ R : ℝ, IsDualPowerSeriesConvOn
        (fun k ↦ c (k + r) * inl (((k + r).descFactorial r : ℕ) : ℝ)) R := by
      intro R; clear ihr x; induction r generalizing c with
      | zero => simpa using hc R
      | succ r ihr =>
        have hidx : ∀ k : ℕ, c (k + (r + 1)) * inl (((k + (r + 1)).descFactorial (r + 1) : ℕ) : ℝ)
            = (c (k + r + 1) * inl ((k + r + 1 : ℕ) : ℝ)) *
              inl (((k + r).descFactorial r : ℕ) : ℝ) := fun k ↦ by
          rw [show k + (r + 1) = (k + r) + 1 by omega, Nat.succ_descFactorial_succ, Nat.cast_mul,
            inl_mul, mul_assoc]
        simpa only [hidx] using ihr (fun R' ↦ (hc R').shift_deriv)
    have hd_r : IsDualDiffAt (iteratedDualDeriv r (dualPowerSeries c)) (-x) := by
      rw [isDualDiffAt_congr_eventuallyEq (G := dualPowerSeries _) (Filter.Eventually.of_forall
        fun t ↦ iteratedDualDeriv_dualPowerSeries r (hc (dualAbs (inl t + inr (-x).snd) + 1))
          (by linarith))]
      exact isDualDiffAt_dualPowerSeries (hconv_r (dualAbs (-x) + 1)) (by linarith)
    obtain ⟨hneg_diff, hneg_deriv⟩ := dual_comp_neg_diff hd_r
    rw [iteratedDualDeriv_succ, dualDeriv_congr_eventuallyEq (G := fun y ↦ (-1 : DualNumber ℝ) ^ r *
        iteratedDualDeriv r (dualPowerSeries c) (-y))
        (Filter.Eventually.of_forall fun t ↦ ihr hc (inl t + inr x.snd)),
      dualDeriv_mul (isDualDiffAt_const _ x) hneg_diff, dualDeriv_const, zero_mul, zero_add,
      hneg_deriv, iteratedDualDeriv_succ, pow_succ]; ring
private lemma isDualPowerSeriesConvOn_shift_one {c : ℕ → DualNumber ℝ} {R : ℝ}
    (hc : IsDualPowerSeriesConvOn c R) : IsDualPowerSeriesConvOn (fun m ↦ c (m + 1)) R := by
  intro r hr0 hrR; rcases eq_or_lt_of_le hr0 with rfl | hrpos
  · refine ⟨(summable_nat_add_iff 1).mp ?_, (summable_nat_add_iff 1).mp ?_⟩ <;> simp
  · refine ⟨(((hc r hr0 hrR).1.comp_injective (add_left_injective 1)).mul_left r⁻¹).congr
        fun m ↦ ?_, (((hc r hr0 hrR).2.comp_injective (add_left_injective 1)).mul_left r⁻¹).congr
        fun m ↦ ?_⟩ <;> (dsimp only [Function.comp_def]; rw [pow_succ']; field_simp [hrpos.ne'])
private lemma dualPowerSeries_eq_zero_add_x_mul {c : ℕ → DualNumber ℝ} {R : ℝ}
    (hc : IsDualPowerSeriesConvOn c R) {x : DualNumber ℝ} (hx : dualAbs x < R) :
    dualPowerSeries c x = c 0 + x * dualPowerSeries (fun m ↦ c (m + 1)) x := by
  have hs := hc.summable_terms hx
  have hs' := (isDualPowerSeriesConvOn_shift_one hc).summable_terms hx; apply TrivSqZeroExt.ext
  · rw [dualPowerSeries_fst, fst_add, dual_fst_mul, dualPowerSeries_fst, hs.1.tsum_eq_zero_add,
      ← tsum_mul_left]; simp only [pow_zero, mul_one]; congr 1
    exact tsum_congr fun m ↦ by simp only [pow_succ', ← mul_assoc, dual_fst_mul, fst_pow]; ring
  · rw [dualPowerSeries_snd, snd_add, dual_snd_mul, dualPowerSeries_fst, dualPowerSeries_snd,
      hs.2.tsum_eq_zero_add, ← tsum_mul_left, ← tsum_mul_left,
      ← (hs'.2.mul_left x.fst).tsum_add (hs'.1.mul_left x.snd), pow_zero, mul_one]
    congr 1
    exact tsum_congr fun m ↦ by simp only [pow_succ', ← mul_assoc, dual_snd_mul, dual_fst_mul]; ring
/-! ### 2. Elementary Special Cases (Section 7, TeX L544–567) -/
private lemma dualHypergeomCoeff_eq {p q : ℕ} (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (k : ℕ) : dualHypergeomCoeff a b k =
    (∏ i : Fin p, (ascPochhammer (DualNumber ℝ) k).eval (a i)) *
      ((∏ j : Fin q, (ascPochhammer (DualNumber ℝ) k).eval (b j)) * inl (k ! : ℝ))⁻¹ := rfl
private lemma realHypergeomCoeff_eq {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ) (k : ℕ) :
    realHypergeomCoeff a b k = (∏ i : Fin p, (ascPochhammer ℝ k).eval (a i)) /
      ((∏ j : Fin q, (ascPochhammer ℝ k).eval (b j)) * (k ! : ℝ)) := rfl
private lemma realHypergeom_eq {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ) (x : ℝ) :
    realHypergeom a b x = ∑' k : ℕ, realHypergeomCoeff a b k * x ^ k := rfl
/-- Special case `p = 0, q = 0` (TeX L546): `{}_0F_0(-; -; \widehat{x}) = e^{\widehat{x}}`. -/
theorem dualHypergeom_zero_zero (x : DualNumber ℝ) : dualHypergeom ![] ![] x = dualExp x := by
  rw [dualHypergeom_eq_dualPowerSeries, show dualHypergeomCoeff (![] : Fin 0 → DualNumber ℝ)
      (![] : Fin 0 → DualNumber ℝ) = fun k ↦ inl ((k ! : ℝ)⁻¹) from
    funext fun k ↦ by ext <;> simp [dualHypergeomCoeff_eq], dualPowerSeries_inv_factorial]
/-- Dual binomial theorem (Eq. (7.1), TeX L550):
`{}_1F_0(\widehat{a}_1; -; \widehat{x}) = (1 - \widehat{x})^{-\widehat{a}_1}`
for `|\widehat{x}| < 1`. -/
theorem dualHypergeom_one_zero (a : DualNumber ℝ) {x : DualNumber ℝ} (hx : dualAbs x < 1) :
    dualHypergeom ![a] ![] x = dualPowDual (1 - x) (-a) := by
  let c : ℕ → DualNumber ℝ := dualHypergeomCoeff ![a] (![] : Fin 0 → DualNumber ℝ)
  have hc0 : c 0 = 1 := by simp [c, dualHypergeomCoeff_eq, inl_one]
  have hconv : IsDualPowerSeriesConvOn c 1 :=
    dualHypergeom_isDualPowerSeriesConvOn_of_eq_succ (q := 0) ![a] ![] fun j ↦ Fin.elim0 j
  have hode_F : ∀ y : DualNumber ℝ, dualAbs y < 1 →
      (1 - y) * dualDeriv (dualPowerSeries c) y = a * dualPowerSeries c y := fun y hy ↦ by
    rw [dualDeriv_dualPowerSeries hconv hy]; have h1 := hconv.summable_terms hy
    have hconv_k : IsDualPowerSeriesConvOn (fun k ↦ c k * inl (k : ℝ)) 1 := by
      simpa [one_mul, add_zero] using hconv.mul_linear 1 0
    have hconv_k' :
        IsDualPowerSeriesConvOn (fun k ↦ (-1 : DualNumber ℝ) * (c k * inl (k : ℝ))) 1 := by
      convert hconv_k.mul_linear 0 (-1) using 1; funext k; ring
    have hadd := dualPowerSeries_add hconv.shift_deriv hconv_k' hy
    rw [dualPowerSeries_const_mul (-1 : DualNumber ℝ) _ y
      (hconv_k.summable_terms hy).1 (hconv_k.summable_terms hy).2] at hadd
    simp only [neg_one_mul, ← sub_eq_add_neg, funext (fun k ↦ by
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      ext <;> simp only [c, dualHypergeomCoeff_eq, Fin.prod_univ_one, Matrix.cons_val_zero,
        Fin.prod_univ_zero, one_mul, ascPochhammer_succ_eval, dual_fst_sub, dual_fst_mul,
        dual_fst_add, dual_snd_sub, dual_snd_mul, dual_snd_add, inl_inv_eq, fst_inl, snd_inl,
        fst_natCast, snd_natCast, Nat.factorial_succ, Nat.cast_mul, mul_inv] <;>
        field_simp [hk1, hfac] <;> ring :
      ∀ k : ℕ, c (k + 1) * inl ((k + 1 : ℕ) : ℝ) - c k * inl (k : ℝ) = a * c k)] at hadd
    have htheta := dualThetaOp_dualPowerSeries hconv hy
    rw [dualThetaOp_def, dualDeriv_dualPowerSeries hconv hy] at htheta
    rw [sub_mul, one_mul, htheta, hadd, dualPowerSeries_const_mul a _ y h1.1 h1.2]
  have hy_pos : ∀ y : DualNumber ℝ, dualAbs y < 1 → 0 < (1 - y).fst := fun y hy ↦ by
    simp only [dual_fst_sub, fst_one]; linarith [(abs_lt.mp (dualAbs_def y ▸ hy)).2]
  let G : DualNumber ℝ → DualNumber ℝ := fun y ↦ dualPowerSeries c y * dualPowDual (1 - y) a
  have hG_const : G x = G (inr x.snd) := by
    refine dual_eq_at_zero_fst_of_dualDeriv_eq_zero (fun y hy ↦ ?_) hx; have hy1 := hy_pos y hy
    have hpt : ∀ z : DualNumber ℝ, inl (-1 : ℝ) * z + inl 1 = 1 - z := fun z ↦ by
      ext <;> simp; ring
    obtain ⟨hp_diff, hp_deriv⟩ := dual_comp_affine_diff (-1) 1
      (by rw [hpt]; exact isDualDiffAt_dualPowDual (c := a) hy1)
    simp_rw [hpt] at hp_diff hp_deriv; have hF_diff := isDualDiffAt_dualPowerSeries hconv hy
    refine ⟨hF_diff.mul hp_diff, ?_⟩; dsimp only [G]
    rw [dualDeriv_mul hF_diff hp_diff,
      show dualDeriv (fun z ↦ dualPowDual (1 - z) a) y = -a * dualPowDual (1 - y) (a - 1) by
        rw [hp_deriv, dualDeriv_dualPowDual hy1]; ext <;> simp,
      show dualPowDual (1 - y) a = (1 - y) * dualPowDual (1 - y) (a - 1) by
        rw [show dualPowDual (1 - y) a = dualPowDual (1 - y) (1 + (a - 1)) by congr 1; ring,
          ← dualPowDual_add_exp hy1 1 (a - 1), dualPowDual_one_exp hy1]]
    linear_combination dualPowDual (1 - y) (a - 1) * hode_F y hy
  have hG0 : G (inr x.snd) = 1 := by
    have hterm0 : ∀ k ≥ 2, c k * (inr x.snd) ^ k = 0 := fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [show (inr x.snd : DualNumber ℝ) ^ (2 + m) = 0 by rw [pow_add, sq]; simp, mul_zero]
    have hF0 : dualPowerSeries c (inr x.snd) = 1 + a * inr x.snd := by
      apply TrivSqZeroExt.ext
      · rw [dualPowerSeries_fst, tsum_eq_single 0 fun k hk ↦ by
            rcases eq_or_ne k 1 with rfl | hk1; · simp
            · rw [hterm0 k (by omega), fst_zero]]; simp [hc0]
      · rw [dualPowerSeries_snd, tsum_eq_single 1 fun k hk ↦ by
            rcases eq_or_ne k 0 with rfl | hk0; · simp [hc0]
            · rw [hterm0 k (by omega), snd_zero]]; simp [c, dualHypergeomCoeff_eq]
    dsimp only [G]; rw [hF0, dualPowDual_eq_dualExp (by simp),
      show dualLog (1 - inr x.snd) = -inr x.snd by ext <;> simp [dualLog_fst, dualLog_snd],
      show a * (-inr x.snd) = inr (-(a.fst * x.snd)) by ext <;> simp [mul_comm], dualExp_inr]
    ext <;> simp [mul_comm]
  have hx1 := hy_pos x hx
  rw [dualHypergeom_eq_dualPowerSeries, show dualPowerSeries c x = G x * dualPowDual (1 - x) (-a) by
      dsimp only [G]; rw [mul_assoc, dualPowDual_add_exp hx1 a (-a), add_neg_cancel,
        dualPowDual_eq_dualExp hx1, zero_mul, dualExp_zero, mul_one], hG_const, hG0, one_mul]
private lemma ascPochhammer_real_one (k : ℕ) : (ascPochhammer ℝ k).eval 1 = (k ! : ℝ) := by
  induction k with | zero => simp | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]; push_cast; ring
private lemma ascPochhammer_real_two (k : ℕ) : (ascPochhammer ℝ k).eval 2 = ((k + 1)! : ℝ) := by
  induction k with | zero => simp | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (k + 1), Nat.factorial_succ k]
    push_cast; ring
private lemma real_ascPochhammer_three_halves (k : ℕ) : (ascPochhammer ℝ k).eval ((3 : ℝ) / 2) =
      (2 * (k : ℝ) + 1) * (ascPochhammer ℝ k).eval ((1 : ℝ) / 2) := by
  have h1 := congrArg (Polynomial.eval ((1 : ℝ) / 2)) (ascPochhammer_succ_left ℝ k)
  have h2 := ascPochhammer_succ_eval k ((1 : ℝ) / 2)
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_one] at h1; rw [show (1 : ℝ) / 2 + 1 = (3 : ℝ) / 2 by ring] at h1; linarith
private lemma real_two_one_half_one_term (k : ℕ) :
    (2 * (k : ℝ) + 1) * realHypergeomCoeff ![(1 : ℝ) / 2, (1 : ℝ)] ![(3 : ℝ) / 2] k = 1 := by
  have hp : (ascPochhammer ℝ k).eval ((1 : ℝ) / 2) ≠ 0 :=
    (ascPochhammer_pos k ((1 : ℝ) / 2) (by norm_num)).ne'
  have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have h2k : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  simp only [realHypergeomCoeff_eq, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.prod_univ_one, real_ascPochhammer_three_halves, ascPochhammer_real_one]
  field_simp [hp, hfac, h2k]
private lemma vec2_inl_eq (a₁ a₂ : ℝ) :
    (![inl a₁, inl a₂] : Fin 2 → DualNumber ℝ) = fun i ↦ inl (![a₁, a₂] i) :=
  funext fun i ↦ by fin_cases i <;> rfl
private lemma vec1_inl_eq (b₁ : ℝ) :
    (![inl b₁] : Fin 1 → DualNumber ℝ) = fun j ↦ inl (![b₁] j) := funext fun j ↦ by fin_cases j; rfl
private lemma dualHypergeom_two_one_real_conv (a₁ a₂ b₁ : ℝ) (hb : ∀ m : ℕ, b₁ ≠ -(m : ℝ)) :
    ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun k : ℕ ↦ |realHypergeomCoeff ![a₁, a₂] ![b₁] k| * r ^ k) := fun r hr0 hr1 ↦ by
  have hconv := dualHypergeom_isDualPowerSeriesConvOn_of_eq_succ (q := 1)
    ![inl a₁, inl a₂] ![inl b₁] fun j m ↦ by fin_cases j; exact hb m
  simpa [vec2_inl_eq, vec1_inl_eq, dualHypergeomCoeff_eq, realHypergeomCoeff_eq,
    dualAscPochhammer_fst, fst_finset_prod', abs_mul, abs_pow, div_eq_mul_inv] using
    (hconv r hr0 hr1).1
private lemma dualHypergeom_two_one_realParams (a₁ a₂ b₁ : ℝ)
    (hb : ∀ m : ℕ, b₁ ≠ -(m : ℝ)) {y : DualNumber ℝ} (hy : dualAbs y < 1) :
    dualHypergeom ![inl a₁, inl a₂] ![inl b₁] y = dualLift (realHypergeom ![a₁, a₂] ![b₁]) y := by
  rw [vec2_inl_eq, vec1_inl_eq]; exact dualHypergeom_realParams_eq_dualLift _ _ y
    (hasDerivAt_real_powerSeries_of_dual (dualHypergeom_two_one_real_conv a₁ a₂ b₁ hb)
      (dualAbs_def y ▸ hy))
private lemma hasDerivAt_real_odd_powerSeries {c : ℕ → ℝ}
    (hc : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun k : ℕ ↦ |c k| * r ^ k)) {t : ℝ} (ht : |t| < 1) :
    HasDerivAt (fun s : ℝ ↦ s * ∑' k : ℕ, c k * (s ^ 2) ^ k)
      (∑' k : ℕ, ((2 * (k : ℝ) + 1) * c k) * (t ^ 2) ^ k) t := by
  have ht2 : |t ^ 2| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg t) ht (by norm_num)
  have hg := hasDerivAt_real_powerSeries_of_dual hc ht2
  have hs0 : Summable (fun k : ℕ ↦ c k * (t ^ 2) ^ k) := Summable.of_norm
    (by simpa [Real.norm_eq_abs, abs_mul, abs_pow] using hc (|t ^ 2|) (abs_nonneg _) ht2)
  have hs1 : Summable (fun k : ℕ ↦ (2 * (k : ℝ) * c k) * (t ^ 2) ^ k) := by
    have hconv : IsDualPowerSeriesConvOn (fun k : ℕ ↦ inl (c k)) 1 :=
      fun r hr0 hr1 ↦ ⟨by simpa using hc r hr0 hr1, by simp⟩
    have hsum' : Summable (fun m : ℕ ↦ c (m + 1) * ((m + 1 : ℕ) : ℝ) * (t ^ 2) ^ m) :=
      Summable.of_norm (by simpa [Real.norm_eq_abs, abs_mul, abs_pow] using
        (hconv.shift_deriv (|t ^ 2|) (abs_nonneg _) ht2).1)
    rw [← summable_nat_add_iff 1]
    exact (hsum'.mul_left (2 * t ^ 2)).congr fun m ↦ by rw [pow_succ']; push_cast; ring
  refine ((hasDerivAt_id t).fun_mul
    (hg.comp (h := fun s : ℝ ↦ s ^ 2) t (by simpa using hasDerivAt_pow 2 t))).congr_deriv ?_
  have hmul : t * ((∑' k : ℕ, c k * ((k : ℝ) * (t ^ 2) ^ (k - 1))) * (2 * t)) =
      ∑' k : ℕ, (2 * (k : ℝ) * c k) * (t ^ 2) ^ k := by
    rw [← tsum_mul_right, ← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
    cases k with | zero => simp | succ m => simp only [Nat.add_sub_cancel, pow_succ']; ring
  simpa [Function.comp_def, hmul, ← hs0.tsum_add hs1] using tsum_congr fun k ↦ by ring
private lemma dualHypergeom_two_one_mul_eq_dualLift {a₁ a₂ b₁ : ℝ}
    (hb : ∀ m : ℕ, b₁ ≠ -(m : ℝ)) {g g' F F' : ℝ → ℝ}
    (hg : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt g (g' t) t)
    (hg_mem : ∀ t ∈ Ioo (-1 : ℝ) 1, g t ∈ Ioo (-1 : ℝ) 1)
    (hF : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt F (F' t) t) (hF0 : F 0 = 0)
    (hderiv : ∀ t ∈ Ioo (-1 : ℝ) 1,
      deriv (fun s : ℝ ↦ s * realHypergeom ![a₁, a₂] ![b₁] (g s)) t = F' t)
    {x : DualNumber ℝ} (hx : dualAbs x < 1) :
    x * dualHypergeom ![inl a₁, inl a₂] ![inl b₁] (dualLift g x) = dualLift F x := by
  have hx1 : x.fst ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp (dualAbs_def x ▸ hx)
  have hxg : dualAbs (dualLift g x) < 1 := by
    simpa only [dualAbs_def, dualLift_fst] using abs_lt.mpr (hg_mem x.fst hx1)
  have hH : ∀ t ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ (realHypergeom ![a₁, a₂] ![b₁]) (g t) :=
    fun t ht ↦ (hasDerivAt_real_powerSeries_of_dual
      (dualHypergeom_two_one_real_conv _ _ _ hb) (abs_lt.mpr (hg_mem t ht))).differentiableAt
  have hd_prod : ∀ t ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ s * realHypergeom ![a₁, a₂] ![b₁] (g s))
        (1 * realHypergeom ![a₁, a₂] ![b₁] (g t) +
          t * (deriv (realHypergeom ![a₁, a₂] ![b₁]) (g t) * g' t)) t := fun t ht ↦
    (hasDerivAt_id t).fun_mul ((hH t ht).hasDerivAt.comp t (hg t ht))
  have hlhs : x * dualLift (realHypergeom ![a₁, a₂] ![b₁]) (dualLift g x) =
      dualLift (fun t : ℝ ↦ t * realHypergeom ![a₁, a₂] ![b₁] (g t)) x := by
    apply TrivSqZeroExt.ext; · simp [dualLift_fst]
    · simp only [dual_snd_mul, dualLift_fst, dualLift_snd, (hd_prod x.fst hx1).deriv,
        (hg x.fst hx1).deriv]; ring
  rw [dualHypergeom_two_one_realParams _ _ _ hb hxg, hlhs]
  refine dualLift_eq_of_hasDerivAt_Ioo (f' := F')
    (fun t ht ↦ (hd_prod t ht).congr_deriv ((hd_prod t ht).deriv.symm.trans (hderiv t ht)))
    hF (by simp [hF0]) hx
private lemma dualLift_sq_eq (x : DualNumber ℝ) : dualLift (fun t : ℝ ↦ t ^ 2) x = x ^ 2 := by
  ext <;> simp [dualLift_fst, dualLift_snd, sq]; ring
private lemma dualLift_neg_sq_eq (x : DualNumber ℝ) :
    dualLift (fun t : ℝ ↦ -(t ^ 2)) x = -(x ^ 2) := by
  ext <;> simp [dualLift_fst, dualLift_snd, sq]; ring
private lemma Ioo_sq_mem (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : t ^ 2 ∈ Ioo (-1 : ℝ) 1 := by
  have h := abs_lt.mp (abs_lt.mpr ht); exact ⟨by nlinarith, by nlinarith⟩
private lemma Ioo_neg_sq_mem (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : -(t ^ 2) ∈ Ioo (-1 : ℝ) 1 := by
  have h := abs_lt.mp (abs_lt.mpr ht); exact ⟨by nlinarith, by nlinarith⟩
/-- Inverse sine specialization (TeX L558). -/
theorem dualHypergeom_two_one_arcsin {x : DualNumber ℝ} (hx : dualAbs x < 1) :
    x * dualHypergeom ![inl ((1 : ℝ) / 2), inl ((1 : ℝ) / 2)] ![inl ((3 : ℝ) / 2)] (x ^ 2) =
      dualLift Real.arcsin x := by
  have hb := ne_neg_nat_of_pos (b := (3 : ℝ) / 2) (by norm_num); rw [← dualLift_sq_eq x]
  refine dualHypergeom_two_one_mul_eq_dualLift hb (fun t _ ↦ by simpa using hasDerivAt_pow 2 t)
    Ioo_sq_mem (fun t ht ↦ Real.hasDerivAt_arcsin ht.1.ne' ht.2.ne) Real.arcsin_zero
    (fun t ht ↦ ?_) hx
  simp_rw [realHypergeom_eq]
  rw [(hasDerivAt_real_odd_powerSeries (dualHypergeom_two_one_real_conv ((1 : ℝ) / 2)
    ((1 : ℝ) / 2) ((3 : ℝ) / 2) hb) (abs_lt.mpr ht)).deriv]
  simp_rw [show ∀ k : ℕ, ((2 * (k : ℝ) + 1) *
      realHypergeomCoeff ![(1 : ℝ) / 2, (1 : ℝ) / 2] ![(3 : ℝ) / 2] k) * (t ^ 2) ^ k =
      ((ascPochhammer ℝ k).eval ((1 : ℝ) / 2) / (k ! : ℝ)) * (t ^ 2) ^ k from fun k ↦ by
    have hp := (ascPochhammer_pos k ((1 : ℝ) / 2) (by norm_num)).ne'
    have h2k : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    simp only [realHypergeomCoeff_eq, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.prod_univ_one, real_ascPochhammer_three_halves]; field_simp [hp, h2k]]
  have h1 := congrArg fst (dualHypergeom_one_zero (inl ((1 : ℝ) / 2)) (x := inl (t ^ 2))
    (by simpa only [dualAbs_inl] using abs_lt.mpr (Ioo_sq_mem t ht)))
  simp only [dualHypergeom_fst, dual_fst_mul, dualHypergeomCoeff_eq, Fin.prod_univ_one,
    Matrix.cons_val_zero, Fin.prod_univ_zero, one_mul, dualAscPochhammer_fst, inl_inv_eq, fst_inl,
    dual_fst_pow, dualPowDual_fst, dual_fst_sub, fst_one, fst_neg, div_eq_mul_inv] at h1 ⊢
  rw [h1, Real.rpow_neg (by linarith [(Ioo_sq_mem t ht).2]), Real.sqrt_eq_rpow, one_div]
/-- Inverse tangent specialization (TeX L560). -/
theorem dualHypergeom_two_one_arctan {x : DualNumber ℝ} (hx : dualAbs x < 1) :
    x * dualHypergeom ![inl ((1 : ℝ) / 2), 1] ![inl ((3 : ℝ) / 2)] (-(x ^ 2)) =
      dualLift Real.arctan x := by
  have hb := ne_neg_nat_of_pos (b := (3 : ℝ) / 2) (by norm_num)
  have h1_inl : (1 : DualNumber ℝ) = inl 1 := rfl; have hhalf_eq : (1 : ℝ) / 2 = 2⁻¹ := one_div 2
  let b32 : ℝ := (3 : ℝ) / 2; rw [h1_inl, hhalf_eq, ← dualLift_neg_sq_eq x]
  refine dualHypergeom_two_one_mul_eq_dualLift (b₁ := b32) hb
    (fun t _ ↦ by simpa using (hasDerivAt_pow 2 t).fun_neg) Ioo_neg_sq_mem
    (fun t _ ↦ Real.hasDerivAt_arctan t) Real.arctan_zero (fun t ht ↦ ?_) hx
  rw [show (fun s : ℝ ↦ s * realHypergeom ![2⁻¹, 1] ![b32] (-(s ^ 2))) =
      fun s : ℝ ↦ s * ∑' k : ℕ, ((-1 : ℝ) ^ k *
        realHypergeomCoeff ![2⁻¹, 1] ![b32] k) * (s ^ 2) ^ k from funext fun s ↦ by
      rw [realHypergeom_eq]; exact congrArg (s * ·) (tsum_congr fun k ↦ by
        rw [neg_eq_neg_one_mul (s ^ 2), mul_pow]; ring), (hasDerivAt_real_odd_powerSeries
      (c := fun k : ℕ ↦ (-1 : ℝ) ^ k * realHypergeomCoeff ![2⁻¹, 1] ![b32] k) (fun r hr0 hr1 ↦ by
        simpa [abs_mul, abs_pow] using dualHypergeom_two_one_real_conv 2⁻¹ 1 b32 hb r hr0 hr1)
      (abs_lt.mpr ht)).deriv]
  simp_rw [show ∀ k : ℕ, ((2 * (k : ℝ) + 1) * ((-1 : ℝ) ^ k *
      realHypergeomCoeff ![2⁻¹, 1] ![b32] k)) * (t ^ 2) ^ k = (-(t ^ 2)) ^ k from fun k ↦ by
    dsimp only [b32]; rw [← hhalf_eq, mul_comm ((-1 : ℝ) ^ k), ← mul_assoc,
      real_two_one_half_one_term k, one_mul, neg_eq_neg_one_mul (t ^ 2), mul_pow]]
  rw [tsum_geometric_of_norm_lt_one (by
    rw [Real.norm_eq_abs, abs_neg, abs_pow]
    exact pow_lt_one₀ (abs_nonneg t) (abs_lt.mpr ht) (by norm_num))]; ring
/-- Logarithm specialization `\log(1 + \widehat{x})` (TeX L562). -/
theorem dualHypergeom_two_one_log_one_add {x : DualNumber ℝ} (hx : dualAbs x < 1) :
    x * dualHypergeom ![1, 1] ![2] (-x) = dualLog (1 + x) := by
  have hb := ne_neg_nat_of_pos (b := 2) (by norm_num)
  have hcoeff_eq : ∀ k : ℕ,
      realHypergeomCoeff ![(1 : ℝ), (1 : ℝ)] ![(2 : ℝ)] k = (k + 1 : ℝ)⁻¹ := fun k ↦ by
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    simp only [realHypergeomCoeff_eq, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.prod_univ_one, ascPochhammer_real_one, ascPochhammer_real_two, Nat.factorial_succ,
      Nat.cast_mul]; push_cast; field_simp [hk1, hfac]
  have hrhs : dualLog (1 + x) = dualLift (fun t : ℝ ↦ Real.log (1 + t)) x := by
    have hx1 : 0 < 1 + x.fst := by linarith [(abs_lt.mp (dualAbs_def x ▸ hx)).1]
    have hd : deriv (fun t : ℝ ↦ Real.log (1 + t)) x.fst = (1 + x.fst)⁻¹ := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_log hx1.ne').comp x.fst ((hasDerivAt_id x.fst).const_add 1)).deriv
    ext <;> simp [dualLift_fst, dualLift_snd, dualLog_fst, dualLog_snd, hd, div_eq_mul_inv,
      mul_comm]
  rw [hrhs, show (1 : DualNumber ℝ) = inl 1 from rfl,
    show (2 : DualNumber ℝ) = inl 2 by ext <;> rfl,
    show -x = dualLift (fun t : ℝ ↦ -t) x by ext <;> simp [dualLift_fst, dualLift_snd]]
  refine dualHypergeom_two_one_mul_eq_dualLift hb
    (fun t _ ↦ by simpa using (hasDerivAt_id t).fun_neg)
    (fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩) (fun t ht ↦ by
      have hp : 0 < 1 + t := by linarith [ht.1]
      simpa [Function.comp_def] using
        (Real.hasDerivAt_log hp.ne').comp t ((hasDerivAt_id t).const_add 1))
    (by simp) (fun t ht ↦ ?_) hx
  have ht_abs : |t| < 1 := abs_lt.mpr ht
  let c : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * realHypergeomCoeff ![(1 : ℝ), (1 : ℝ)] ![(2 : ℝ)] k
  have hc_conv : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun k : ℕ ↦ |c k| * r ^ k) := fun r h0 h1 ↦ by
    simpa [c, abs_mul, abs_pow] using dualHypergeom_two_one_real_conv 1 1 2 hb r h0 h1
  rw [show (fun s : ℝ ↦ s * realHypergeom ![(1 : ℝ), (1 : ℝ)] ![(2 : ℝ)] (-s)) =
      fun s : ℝ ↦ id s * ∑' k : ℕ, c k * s ^ k from funext fun s ↦ by
      rw [id_eq, realHypergeom_eq]; exact congrArg (s * ·) (tsum_congr fun k ↦ by
        dsimp only [c]; rw [neg_eq_neg_one_mul s, mul_pow]; ring),
    ((hasDerivAt_id t).fun_mul (hasDerivAt_real_powerSeries_of_dual hc_conv ht_abs)).deriv]
  have hs0 : Summable (fun k : ℕ ↦ c k * t ^ k) := Summable.of_norm
    (by simpa [Real.norm_eq_abs, abs_mul, abs_pow] using hc_conv (|t|) (abs_nonneg t) ht_abs)
  have hs1 : Summable (fun k : ℕ ↦ t * (c k * ((k : ℝ) * t ^ (k - 1)))) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg t) ht_abs) fun k ↦ ?_
    cases k with | zero => simp | succ m =>
      have hm2 : (0 : ℝ) < (m + 1 : ℕ) + 1 := by positivity
      simp only [c, hcoeff_eq, Nat.add_sub_cancel, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg,
        abs_one, one_pow, one_mul, abs_inv, abs_of_pos hm2, Nat.abs_cast]
      calc |t| * (((m + 1 : ℕ) + 1 : ℝ)⁻¹ * (((m + 1 : ℕ) : ℝ) * |t| ^ m))
        _ = (((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) + 1 : ℝ)) * (|t| * |t| ^ m) := by ring
        _ ≤ 1 * (|t| * |t| ^ m) := by gcongr; exact (div_le_one hm2).mpr (by linarith)
        _ = |t| ^ (m + 1) := by rw [one_mul, ← pow_succ']
  rw [one_mul, id_eq, ← tsum_mul_left, ← hs0.tsum_add hs1,
    show (∑' k : ℕ, (c k * t ^ k + t * (c k * ((k : ℝ) * t ^ (k - 1))))) = ∑' k : ℕ, (-t) ^ k from
      tsum_congr fun k ↦ by cases k with
        | zero => simp [c, realHypergeomCoeff_eq]
        | succ m =>
          have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
          simp only [c, Nat.add_sub_cancel, hcoeff_eq, pow_succ', neg_eq_neg_one_mul t, mul_pow]
          push_cast; field_simp [hm1]; ring,
    tsum_geometric_of_norm_lt_one (by simpa [Real.norm_eq_abs] using ht_abs)]
  have hp : 0 < 1 + t := by linarith [ht.1]
  field_simp [hp.ne']; ring
/-- Logarithm ratio specialization (TeX L564). -/
theorem dualHypergeom_two_one_log_ratio {x : DualNumber ℝ} (hx : dualAbs x < 1) :
    2 * x * dualHypergeom ![inl ((1 : ℝ) / 2), 1] ![inl ((3 : ℝ) / 2)] (x ^ 2) =
      dualLog ((1 + x) * (1 - x)⁻¹) := by
  have hb := ne_neg_nat_of_pos (b := (3 : ℝ) / 2) (by norm_num)
  have hx1 : x.fst ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp (dualAbs_def x ▸ hx)
  have hd_lr : ∀ {t : ℝ}, t ∈ Ioo (-1 : ℝ) 1 →
      HasDerivAt (fun s : ℝ ↦ Real.log ((1 + s) * (1 - s)⁻¹)) (2 * (1 - t ^ 2)⁻¹) t := by
    intro t ht; have hp : 0 < 1 + t := by linarith [ht.1]
    have hm : 0 < 1 - t := by linarith [ht.2]
    refine ((((Real.hasDerivAt_log hp.ne').comp t ((hasDerivAt_id t).const_add 1)).sub
      ((Real.hasDerivAt_log hm.ne').comp t ((hasDerivAt_id t).const_sub 1))).congr_of_eventuallyEq
      (by filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
          dsimp only [Pi.sub_apply, Function.comp_def]
          rw [Real.log_mul (by linarith [hs.1]) (inv_ne_zero (by linarith [hs.2])), Real.log_inv]
          ring)).congr_deriv ?_
    simp only [mul_one, mul_neg]; rw [show 1 - t ^ 2 = (1 + t) * (1 - t) by ring]
    field_simp [hp.ne', hm.ne']; ring
  have hrhs : dualLog ((1 + x) * (1 - x)⁻¹) =
      dualLift (fun t : ℝ ↦ Real.log ((1 + t) * (1 - t)⁻¹)) x := by
    have hm1 : 0 < 1 - x.fst := by linarith [hx1.2]
    apply TrivSqZeroExt.ext; · simp [dualLift_fst, dualLog_fst]
    · simp only [dualLift_snd, (hd_lr hx1).deriv, dualLog_snd, dual_snd_mul, dual_fst_add,
        fst_one, dual_snd_add, snd_one, zero_add, dual_fst_inv, dual_snd_inv, dual_fst_sub,
        dual_snd_sub, zero_sub, dual_fst_mul,
        show 1 - x.fst ^ 2 = (1 + x.fst) * (1 - x.fst) by ring]; field_simp [hm1.ne']; ring
  rw [hrhs, mul_assoc (2 : DualNumber ℝ), show (1 : DualNumber ℝ) = inl 1 from rfl,
    ← dualLift_sq_eq x]
  have hhalf := dualHypergeom_two_one_mul_eq_dualLift (a₁ := (1 : ℝ) / 2) (a₂ := 1)
    (b₁ := (3 : ℝ) / 2) (g := fun t : ℝ ↦ t ^ 2) (F := fun y : ℝ ↦ (2⁻¹ : ℝ) *
      Real.log ((1 + y) * (1 - y)⁻¹)) hb (fun t _ ↦ by simpa using hasDerivAt_pow 2 t) Ioo_sq_mem
    (fun _ ht ↦ (hd_lr ht).const_mul (2⁻¹ : ℝ)) (by simp) (fun t ht ↦ ?_) hx
  · rw [hhalf, show (2 : DualNumber ℝ) = inl 2 by ext <;> rfl]
    ext <;> simp [dualLift_fst, dualLift_snd]; ring
  · simp_rw [realHypergeom_eq]
    rw [(hasDerivAt_real_odd_powerSeries (dualHypergeom_two_one_real_conv
      ((1 : ℝ) / 2) 1 ((3 : ℝ) / 2) hb) (abs_lt.mpr ht)).deriv]
    simp_rw [real_two_one_half_one_term, one_mul]
    rw [tsum_geometric_of_norm_lt_one (by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_lt_one₀ (abs_nonneg t) (abs_lt.mpr ht) (by norm_num))]; ring
private lemma ascPochhammer_dual_one (k : ℕ) :
    (ascPochhammer (DualNumber ℝ) k).eval (1 : DualNumber ℝ) = inl (k ! : ℝ) := by
  induction k with | zero => simp [inl_one] | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, show (1 : DualNumber ℝ) + (k : DualNumber ℝ) =
      inl ((k + 1 : ℕ) : ℝ) by ext <;> simp [add_comm], ← inl_mul, Nat.factorial_succ,
      Nat.cast_mul, mul_comm]
private lemma ascPochhammer_dual_neg_nat (n k : ℕ) :
    (ascPochhammer (DualNumber ℝ) k).eval (-(n : DualNumber ℝ)) =
      (-1 : DualNumber ℝ) ^ k * inl ((n.descFactorial k : ℕ) : ℝ) := by
  induction k with | zero => simp [inl_one] | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.descFactorial_succ, Nat.cast_mul, inl_mul, pow_succ]
    by_cases hkn : k ≤ n
    · rw [show -(n : DualNumber ℝ) + (k : DualNumber ℝ) = (-1 : DualNumber ℝ) *
        inl ((n - k : ℕ) : ℝ) by rw [Nat.cast_sub hkn]; ext <;> simp; ring]; ring
    · push Not at hkn; simp [Nat.descFactorial_of_lt hkn]
/-- Polynomial specialization `{}_2F_1(-n, 1; 1; -\widehat{x}) = (1 + \widehat{x})^n` (TeX L566). -/
theorem dualHypergeom_two_one_neg_nat (n : ℕ) (x : DualNumber ℝ) :
    dualHypergeom ![-(n : DualNumber ℝ), 1] ![1] (-x) = (1 + x) ^ n := by
  have hneg_pow : ∀ (z : DualNumber ℝ) (m : ℕ), (-z) ^ m = (-1 : DualNumber ℝ) ^ m * z ^ m :=
    fun z m ↦ by rw [neg_eq_neg_one_mul z, mul_pow]
  have hterm : ∀ k : ℕ, dualHypergeomCoeff ![-(n : DualNumber ℝ), 1] ![1] k * (-x) ^ k =
      if k ≤ n then (n.choose k : DualNumber ℝ) * x ^ k else 0 := fun k ↦ by
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [hneg_pow x k]
    simp only [dualHypergeomCoeff_eq, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.prod_univ_one, ascPochhammer_dual_one, ascPochhammer_dual_neg_nat,
      dual_mul_inv, inl_inv_eq]
    split_ifs with hkn
    · have hfac_inv : (inl (k ! : ℝ) : DualNumber ℝ) * inl ((k ! : ℝ)⁻¹) = 1 := by
        rw [← inl_mul, mul_inv_cancel₀ hk_ne, inl_one]
      have hchoose : (inl ((n.descFactorial k : ℕ) : ℝ) : DualNumber ℝ) * inl ((k ! : ℝ)⁻¹) =
          (n.choose k : DualNumber ℝ) := by
        rw [← inl_mul, ← div_eq_mul_inv, ← Nat.cast_div (Nat.factorial_dvd_descFactorial n k) hk_ne,
          ← Nat.choose_eq_descFactorial_div_factorial n k, TrivSqZeroExt.inl_natCast]
      have hsign : (-1 : DualNumber ℝ) ^ k * (-1 : DualNumber ℝ) ^ k = 1 := by
        rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
      calc (-1 : DualNumber ℝ) ^ k * inl ((n.descFactorial k : ℕ) : ℝ) * inl (k ! : ℝ) *
            (inl ((k ! : ℝ)⁻¹) * inl ((k ! : ℝ)⁻¹)) * ((-1 : DualNumber ℝ) ^ k * x ^ k)
          = ((-1 : DualNumber ℝ) ^ k * (-1 : DualNumber ℝ) ^ k) *
            (inl ((n.descFactorial k : ℕ) : ℝ) * inl ((k ! : ℝ)⁻¹)) *
            (inl (k ! : ℝ) * inl ((k ! : ℝ)⁻¹)) * x ^ k := by ring
        _ = (n.choose k : DualNumber ℝ) * x ^ k := by rw [hsign, hchoose, hfac_inv]; ring
    · push Not at hkn; simp [Nat.descFactorial_of_lt hkn]
  have hsum : (∑ k ∈ Finset.range (n + 1), (n.choose k : DualNumber ℝ) * x ^ k) = (1 + x) ^ n := by
    rw [add_comm 1 x, add_pow]; exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
  have htsum : dualHypergeom ![-(n : DualNumber ℝ), 1] ![1] (-x) = ∑ k ∈ Finset.range (n + 1),
      dualHypergeomCoeff ![-(n : DualNumber ℝ), 1] ![1] k * (-x) ^ k := by
    apply TrivSqZeroExt.ext
    · simp only [dualHypergeom_fst, fst_sum]
      exact tsum_eq_sum fun k hk ↦ by simp [hterm, show ¬ k ≤ n by simp at hk; omega]
    · simp only [dualHypergeom_snd, snd_sum]
      exact tsum_eq_sum fun k hk ↦ by simp [hterm, show ¬ k ≤ n by simp at hk; omega]
  rw [htsum, ← hsum]; exact Finset.sum_congr rfl fun k hk ↦ by
    simp [hterm, show k ≤ n by simp at hk; omega]
/-! ### 3. Dual Confluent Hypergeometric Function `{}_1F_1` (TeX L554, L576–608) -/
/-- Dual-valued confluent hypergeometric function `{}_1F_1(\widehat{a}; \widehat{b}; \widehat{x})`
(Eq. (7.2), TeX L554). -/
@[expose] noncomputable def dualConfluent (a b x : DualNumber ℝ) : DualNumber ℝ :=
  dualHypergeom ![a] ![b] x
theorem dualConfluent_def (a b x : DualNumber ℝ) :
    dualConfluent a b x = dualHypergeom ![a] ![b] x := rfl
@[simp] theorem dualConfluent_fst (a b x : DualNumber ℝ) : (dualConfluent a b x).fst =
    ∑' k : ℕ, (dualHypergeomCoeff ![a] ![b] k * x ^ k).fst := dualHypergeom_fst ![a] ![b] x
@[simp] theorem dualConfluent_snd (a b x : DualNumber ℝ) : (dualConfluent a b x).snd =
    ∑' k : ℕ, (dualHypergeomCoeff ![a] ![b] k * x ^ k).snd := dualHypergeom_snd ![a] ![b] x
@[simp] theorem dualConfluent_zero_right (a b : DualNumber ℝ) : dualConfluent a b 0 = 1 :=
  dualHypergeom_zero ![a] ![b]
/-- Diagonal specialization `{}_1F_1(\widehat{b}; \widehat{b}; \widehat{x}) = e^{\widehat{x}}`. -/
theorem dualConfluent_self {b : DualNumber ℝ} (hb : ∀ m : ℕ, b.fst ≠ -(m : ℝ))
    (x : DualNumber ℝ) : dualConfluent b b x = dualExp x := by
  rw [dualConfluent_def, dualHypergeom_eq_dualPowerSeries, show dualHypergeomCoeff ![b] ![b] =
      fun k : ℕ ↦ inl ((k ! : ℝ)⁻¹) from funext fun k ↦ by
    simp only [dualHypergeomCoeff_eq, Fin.prod_univ_one, Matrix.cons_val_zero]
    rw [dual_mul_inv, ← mul_assoc, mul_inv_of_fst_ne_zero (dualAscPochhammer_fst_ne_zero hb k),
      one_mul, inl_inv_eq], dualPowerSeries_inv_factorial]
/-- Entire absolute convergence of `{}_1F_1(\widehat{a}; \widehat{b}; \widehat{x})` (TeX L576). -/
theorem dualConfluent_absConv (a b : DualNumber ℝ) (hb : ∀ m : ℕ, b.fst ≠ -(m : ℝ))
    (x : DualNumber ℝ) : IsDualHypergeomAbsConv ![a] ![b] x :=
  dualHypergeom_absConv_of_le (by omega : 1 ≤ 1) ![a] ![b] (fun j ↦ by fin_cases j; exact hb) x
theorem dualConfluent_isDualPowerSeriesConvOn (a b : DualNumber ℝ)
    (hb : ∀ m : ℕ, b.fst ≠ -(m : ℝ)) (R : ℝ) :
    IsDualPowerSeriesConvOn (dualHypergeomCoeff ![a] ![b]) R :=
  dualHypergeom_isDualPowerSeriesConvOn_of_le (by omega : 1 ≤ 1) ![a] ![b]
    (fun j ↦ by fin_cases j; exact hb) R
theorem isDualDiffAt_dualConfluent (a b : DualNumber ℝ) (hb : ∀ m : ℕ, b.fst ≠ -(m : ℝ))
    (x : DualNumber ℝ) : IsDualDiffAt (dualConfluent a b) x := isDualDiffAt_dualPowerSeries
    (dualConfluent_isDualPowerSeriesConvOn a b hb (dualAbs x + 1)) (by linarith)
/-- Dual confluent hypergeometric differential equation (TeX L578). -/
theorem dualConfluent_ode (a b : DualNumber ℝ) (hb : ∀ m : ℕ, b.fst ≠ -(m : ℝ))
    (x : DualNumber ℝ) : dualThetaOp (dualThetaShift (b - 1) (dualConfluent a b)) x -
      x * dualThetaShift a (dualConfluent a b) x = 0 :=
  dualHypergeom_ode ![a] ![b] (fun j ↦ by fin_cases j; exact hb)
    (dualConfluent_isDualPowerSeriesConvOn a b hb (dualAbs x + 1)) (by linarith)
/-- Kummer's first transformation:
`e^{-\widehat{x}} \, {}_1F_1(\widehat{a}; \widehat{b}; \widehat{x}) =
 {}_1F_1(\widehat{b} - \widehat{a}; \widehat{b}; -\widehat{x})`. -/
theorem dualConfluent_kummer_transform (a b : DualNumber ℝ) (hb : ∀ m : ℕ, b.fst ≠ -(m : ℝ))
    (x : DualNumber ℝ) : dualExp (-x) * dualConfluent a b x = dualConfluent (b - a) b (-x) := by
  let f : ℕ → DualNumber ℝ := fun j ↦ inl ((j ! : ℝ)⁻¹) * (-x) ^ j
  let g : ℕ → DualNumber ℝ := fun k ↦ dualHypergeomCoeff ![a] ![b] k * x ^ k
  have hfs := (isDualPowerSeriesConvOn_inv_factorial (dualAbs (-x) + 1)).summable_terms
    (x := -x) (by linarith)
  have hfn1 : Summable (fun j ↦ ‖(f j).fst‖) :=
    Summable.of_norm (by simpa [f, Real.norm_eq_abs, abs_abs] using hfs.1.abs)
  have hfn2 : Summable (fun j ↦ ‖(f j).snd‖) :=
    Summable.of_norm (by simpa [f, Real.norm_eq_abs, abs_abs] using hfs.2.abs)
  have hterm : ∀ n k, k ∈ Finset.range (n + 1) → f (n - k) * g k =
      ((n.choose k : DualNumber ℝ) * (-1 : DualNumber ℝ) ^ k *
        (ascPochhammer ℝ[ε] k).eval (b - (b - a)) * (ascPochhammer ℝ[ε] (n - k)).eval (b + k)) *
        (((ascPochhammer (DualNumber ℝ) n).eval b * inl (n ! : ℝ))⁻¹ * (-x) ^ n) := fun n k hk ↦ by
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hchoose_fac : (inl (((n - k)! : ℝ)⁻¹) : DualNumber ℝ) * inl ((k ! : ℝ)⁻¹) =
        (n.choose k : DualNumber ℝ) * inl ((n ! : ℝ)⁻¹) := by
      have hnat : ((n.choose k * k ! * (n - k)! : ℕ) : ℝ) = (n ! : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
      push_cast at hnat; have hc0 : (n.choose k : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
      rw [← inl_mul, ← show (n.choose k : ℝ) * (n ! : ℝ)⁻¹ = (((n - k)! : ℝ)⁻¹) * ((k ! : ℝ)⁻¹) by
        rw [← hnat, mul_inv, mul_inv]; field_simp [hc0], inl_mul, TrivSqZeroExt.inl_natCast]
    have hxpow : (-x) ^ (n - k) * x ^ k = (-1 : DualNumber ℝ) ^ k * (-x) ^ n := by
      rw [neg_eq_neg_one_mul x, mul_pow, mul_pow]
      calc (-1 : DualNumber ℝ) ^ (n - k) * x ^ (n - k) * x ^ k
        _ = (-1 : DualNumber ℝ) ^ (n - k) * (x ^ (n - k) * x ^ k) := by ring
        _ = (-1 : DualNumber ℝ) ^ (n - k) * x ^ n := by rw [← pow_add, Nat.sub_add_cancel hkn]
        _ = (-1 : DualNumber ℝ) ^ (n - k) *
              (((-1 : DualNumber ℝ) ^ k * (-1 : DualNumber ℝ) ^ k) * x ^ n) := by
            rw [← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
        _ = (-1 : DualNumber ℝ) ^ k *
              (((-1 : DualNumber ℝ) ^ (n - k) * (-1 : DualNumber ℝ) ^ k) * x ^ n) := by ring
        _ = (-1 : DualNumber ℝ) ^ k * ((-1 : DualNumber ℝ) ^ n * x ^ n) := by
            rw [← pow_add, Nat.sub_add_cancel hkn]
    have hadd := dualAscPochhammer_add b k (n - k); rw [Nat.add_sub_cancel' hkn] at hadd
    simp only [f, g, dualHypergeomCoeff_eq, Fin.prod_univ_one, Matrix.cons_val_zero,
      show b - (b - a) = a by ring, dual_mul_inv, inl_inv_eq, hadd]
    rw [show inl (((n - k)! : ℝ)⁻¹) * (-x) ^ (n - k) * ((ascPochhammer (DualNumber ℝ) k).eval a *
          (((ascPochhammer (DualNumber ℝ) k).eval b)⁻¹ * inl ((k ! : ℝ)⁻¹)) * x ^ k) =
        (inl (((n - k)! : ℝ)⁻¹) * inl ((k ! : ℝ)⁻¹)) * (ascPochhammer (DualNumber ℝ) k).eval a *
          ((ascPochhammer ℝ[ε] k).eval b)⁻¹ * ((-x) ^ (n - k) * x ^ k) by ring, hchoose_fac, hxpow]
    linear_combination ((n.choose k : DualNumber ℝ) * inl ((n ! : ℝ)⁻¹) *
      (ascPochhammer (DualNumber ℝ) k).eval a * ((ascPochhammer (DualNumber ℝ) k).eval b)⁻¹ *
      ((-1 : DualNumber ℝ) ^ k * (-x) ^ n)) *
      (mul_inv_of_fst_ne_zero (dualAscPochhammer_fst_ne_zero (hb_add_nat hb k) (n - k))).symm
  have hcauchy : ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), f (n - k) * g k) =
      dualHypergeomCoeff ![b - a] ![b] n * (-x) ^ n := fun n ↦ by
    rw [Finset.sum_congr rfl (hterm n), ← Finset.sum_mul,
      sum_choose_neg_one_pow_ascPochhammer (b - a) b n]; simp [dualHypergeomCoeff_eq, mul_assoc]
  have hrefl : ∀ (u v : ℕ → ℝ) (n : ℕ), (∑ k ∈ Finset.range (n + 1), u k * v (n - k)) =
      ∑ k ∈ Finset.range (n + 1), u (n - k) * v k := fun u v n ↦ by
    rw [← Finset.sum_range_reflect (fun k ↦ u k * v (n - k)) (n + 1)]
    exact Finset.sum_congr rfl fun k hk ↦ by
      have := Finset.mem_range.mp hk; rw [show n + 1 - 1 - k = n - k by omega,
        show n - (n - k) = k by omega]
  apply TrivSqZeroExt.ext
  · rw [dual_fst_mul, ← dualPowerSeries_inv_factorial (-x), dualPowerSeries_fst, dualConfluent_fst,
      dualConfluent_fst, (hasSum_sum_range_mul_of_summable_norm hfn1
        (dualConfluent_absConv a b hb x).1).tsum_eq.symm]
    exact tsum_congr fun n ↦ by
      rw [hrefl (fun k ↦ (f k).fst) (fun k ↦ (g k).fst), ← hcauchy n, fst_sum]
      exact Finset.sum_congr rfl fun k _ ↦ (dual_fst_mul _ _).symm
  · rw [dual_snd_mul, ← dualPowerSeries_inv_factorial (-x), dualPowerSeries_fst,
      dualPowerSeries_snd, dualConfluent_fst, dualConfluent_snd, dualConfluent_snd,
      ← (hasSum_sum_range_mul_of_summable_norm hfn1 (dualConfluent_absConv a b hb x).2).tsum_eq,
      ← (hasSum_sum_range_mul_of_summable_norm hfn2 (dualConfluent_absConv a b hb x).1).tsum_eq,
      ← (hasSum_sum_range_mul_of_summable_norm hfn1
        (dualConfluent_absConv a b hb x).2).summable.tsum_add
        (hasSum_sum_range_mul_of_summable_norm hfn2 (dualConfluent_absConv a b hb x).1).summable]
    exact tsum_congr fun n ↦ by
      rw [hrefl (fun k ↦ (f k).fst) (fun k ↦ (g k).snd),
        hrefl (fun k ↦ (f k).snd) (fun k ↦ (g k).fst), ← Finset.sum_add_distrib, ← hcauchy n,
        snd_sum]; exact Finset.sum_congr rfl fun k _ ↦ (dual_snd_mul _ _).symm
/-! ### 4. Six Differential Formulas for `{}_1F_1` (TeX L581–592) -/
/-- Differential formula 1 (TeX L582). -/
theorem iteratedDualDeriv_dualConfluent (r : ℕ) (a b : DualNumber ℝ)
    (hb : ∀ m : ℕ, b.fst ≠ -(m : ℝ)) (x : DualNumber ℝ) :
    iteratedDualDeriv r (dualConfluent a b) x = dualDiv ((ascPochhammer (DualNumber ℝ) r).eval a)
        ((ascPochhammer (DualNumber ℝ) r).eval b) * dualConfluent (a + r) (b + r) x := by
  have h := iteratedDualDeriv_dualHypergeom r ![a] ![b] (fun j ↦ by fin_cases j; exact hb)
    (dualConfluent_isDualPowerSeriesConvOn a b hb (dualAbs x + 1)) (by linarith)
    (dualHypergeom_absConv_of_le (by omega : 1 ≤ 1)
      (fun i : Fin 1 ↦ ![a] i + (r : DualNumber ℝ)) (fun j : Fin 1 ↦ ![b] j + (r : DualNumber ℝ))
      (fun j ↦ by fin_cases j; exact hb_add_nat hb r) x)
  rw [show (fun i : Fin 1 ↦ ![a] i + (r : DualNumber ℝ)) = ![a + (r : DualNumber ℝ)] from
      funext fun i ↦ by fin_cases i; rfl,
    show (fun j : Fin 1 ↦ ![b] j + (r : DualNumber ℝ)) = ![b + (r : DualNumber ℝ)] from
      funext fun j ↦ by fin_cases j; rfl] at h
  exact h.trans (by simp [dualConfluent_def, dualDiv_def])
private lemma dual_mul_inv_eq_of_mul_eq {u v w z : DualNumber ℝ} (hu : u.fst ≠ 0) (hz : z.fst ≠ 0)
    (h : u * v = w * z) : w * u⁻¹ = v * z⁻¹ := by
  linear_combination (w * u⁻¹) * (mul_inv_of_fst_ne_zero hz).symm + (u⁻¹ * z⁻¹) * h.symm +
    (v * z⁻¹) * inv_mul_of_fst_ne_zero hu
private lemma iteratedDualDeriv_dualPowDual_mul_series (r : ℕ) (γ : DualNumber ℝ)
    {d : ℕ → DualNumber ℝ} (hd : ∀ R : ℝ, IsDualPowerSeriesConvOn d R)
    {x : DualNumber ℝ} (hx : 0 < x.fst) :
    iteratedDualDeriv r (fun y ↦ dualPowDual y γ * dualPowerSeries d y) x =
      dualPowDual x (γ - (r : DualNumber ℝ)) * dualPowerSeries (fun k ↦
          d k * (ascPochhammer (DualNumber ℝ) r).eval (γ + (k : DualNumber ℝ) + 1 - r)) x := by
  induction r generalizing γ x with | zero => simp | succ r ihr =>
    let P (s : ℕ) (δ : DualNumber ℝ) (k : ℕ) :=
      (ascPochhammer (DualNumber ℝ) s).eval (δ + (k : DualNumber ℝ) + 1 - s)
    have hd_conv : IsDualPowerSeriesConvOn (fun k ↦ d k * P r γ k) (dualAbs x + 1) := by
      clear ihr hx; induction r generalizing γ with | zero => simpa [P] using hd _ | succ r ihr =>
        simp_rw [show ∀ k : ℕ, d k * P (r + 1) γ k = (d k * P r (γ - 1) k) * (1 * inl (k : ℝ) + γ)
          from fun k ↦ by
            dsimp only [P]; rw [ascPochhammer_succ_eval, TrivSqZeroExt.inl_natCast,
              show γ + (k : DualNumber ℝ) + 1 - ((r + 1 : ℕ) : DualNumber ℝ) =
                (γ - 1) + (k : DualNumber ℝ) + 1 - (r : DualNumber ℝ) by push_cast; ring,
              show (γ - 1) + (k : DualNumber ℝ) + 1 - (r : DualNumber ℝ) + (r : DualNumber ℝ) =
                1 * (k : DualNumber ℝ) + γ by ring]; ring]
        exact (ihr (γ - 1)).mul_linear 1 γ
    have htheta := dualThetaOp_dualPowerSeries hd_conv (by linarith)
    rw [dualThetaOp_def, dualDeriv_dualPowerSeries hd_conv (by linarith)] at htheta
    simp_rw [TrivSqZeroExt.inl_natCast] at htheta
    have hcoeff_step : (fun k : ℕ ↦ (γ - (r : DualNumber ℝ)) * (d k * P r γ k) +
        (d k * P r γ k) * (k : DualNumber ℝ)) = fun k ↦ d k * P (r + 1) γ k := funext fun k ↦ by
      dsimp only [P]
      have h1 := eval_ascPochhammer_succ_left
        (γ + (k : DualNumber ℝ) + 1 - ((r + 1 : ℕ) : DualNumber ℝ)) r
      rw [show γ + (k : DualNumber ℝ) + 1 - ((r + 1 : ℕ) : DualNumber ℝ) + 1 =
          γ + (k : DualNumber ℝ) + 1 - (r : DualNumber ℝ) by push_cast; ring,
        ← ascPochhammer_succ_eval] at h1
      push_cast at h1 ⊢
      linear_combination (d k) * h1 + (d k * P r γ k) *
        (by ring : γ + (k : DualNumber ℝ) + 1 - ((r : DualNumber ℝ) + 1) =
          (γ - (r : DualNumber ℝ)) + (k : DualNumber ℝ))
    rw [iteratedDualDeriv_succ, dualDeriv_congr_eventuallyEq (G := fun y ↦
        dualPowDual y (γ - (r : DualNumber ℝ)) * dualPowerSeries (fun k ↦ d k * P r γ k) y)
        (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht ↦ ihr γ (by simpa using ht)),
      dualDeriv_mul (isDualDiffAt_dualPowDual hx)
        (isDualDiffAt_dualPowerSeries hd_conv (by linarith)),
      dualDeriv_dualPowDual hx, dualDeriv_dualPowerSeries hd_conv (by linarith),
      show γ - (r : DualNumber ℝ) - 1 = γ - ((r + 1 : ℕ) : DualNumber ℝ) by push_cast; ring,
      show dualPowDual x (γ - (r : DualNumber ℝ)) =
        x * dualPowDual x (γ - ((r + 1 : ℕ) : DualNumber ℝ)) by
        rw [show γ - (r : DualNumber ℝ) = 1 + (γ - ((r + 1 : ℕ) : DualNumber ℝ)) by push_cast; ring,
          ← dualPowDual_add_exp hx 1 _, dualPowDual_one_exp hx],
      ← hcoeff_step, ← dualPowerSeries_add
        (by simpa [mul_comm] using hd_conv.mul_linear 0 (γ - (r : DualNumber ℝ)))
        (by simpa [one_mul, add_zero] using hd_conv.mul_linear 1 0) (by linarith),
      dualPowerSeries_const_mul _ _ x (hd_conv.summable_terms (by linarith)).1
        (hd_conv.summable_terms (by linarith)).2, ← htheta]
    simp_rw [TrivSqZeroExt.inl_natCast]; ring
private lemma ascPochhammer_b_sub_r_ratio {b : DualNumber ℝ} {r k : ℕ}
    (hb0 : ∀ m : ℕ, b.fst ≠ -(m : ℝ)) (hb : ∀ m : ℕ, (b - (r : DualNumber ℝ)).fst ≠ -(m : ℝ)) :
    ((ascPochhammer ℝ[ε] k).eval b)⁻¹ * (ascPochhammer ℝ[ε] r).eval ((b - r) + (k : DualNumber ℝ)) =
    (-1 : DualNumber ℝ) ^ r * (ascPochhammer (DualNumber ℝ) r).eval (1 - b) *
      ((ascPochhammer (DualNumber ℝ) k).eval (b - r))⁻¹ := by
  have hpoch1 := dualAscPochhammer_add_comm (b - r) r k
  rw [show (b - r) + (r : DualNumber ℝ) = b by ring] at hpoch1
  have h1 := dualAscPochhammer_neg (b - 1) r
  rw [show -(b - 1) = 1 - b by ring, show 1 + (b - 1) - r = b - r by ring] at h1
  rw [mul_comm (((ascPochhammer (DualNumber ℝ) k).eval b)⁻¹),
    dual_mul_inv_eq_of_mul_eq (dualAscPochhammer_fst_ne_zero hb0 k)
      (dualAscPochhammer_fst_ne_zero hb k) (by rw [mul_comm, hpoch1, mul_comm]),
    show (ascPochhammer (DualNumber ℝ) r).eval (b - r) =
      (-1 : DualNumber ℝ) ^ r * (ascPochhammer (DualNumber ℝ) r).eval (1 - b) by
      simpa [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg] using
        (congrArg ((-1 : DualNumber ℝ) ^ r * ·) h1).symm]
private lemma dualConfluent_coeff_add_poch (r : ℕ) (c b : DualNumber ℝ) (k : ℕ) :
    dualHypergeomCoeff ![c] ![b] k * (ascPochhammer ℝ[ε] r).eval (c + (k : DualNumber ℝ)) =
    (ascPochhammer (DualNumber ℝ) r).eval c * dualHypergeomCoeff ![c + r] ![b] k := by
  simp only [dualHypergeomCoeff_eq, Fin.prod_univ_one, Matrix.cons_val_zero]
  linear_combination ((ascPochhammer (DualNumber ℝ) k).eval b * inl (k ! : ℝ))⁻¹ *
    dualAscPochhammer_add_comm c k r
private lemma dualConfluent_coeff_sub_poch (r : ℕ) (a b : DualNumber ℝ)
    (hb0 : ∀ m : ℕ, b.fst ≠ -(m : ℝ))
    (hb : ∀ m : ℕ, (b - (r : DualNumber ℝ)).fst ≠ -(m : ℝ)) (k : ℕ) :
    dualHypergeomCoeff ![a] ![b] k * (ascPochhammer ℝ[ε] r).eval ((b - r) + (k : DualNumber ℝ)) =
    (-1 : DualNumber ℝ) ^ r * (ascPochhammer (DualNumber ℝ) r).eval (1 - b) *
      dualHypergeomCoeff ![a] ![b - r] k := by
  simp only [dualHypergeomCoeff_eq, Fin.prod_univ_one, Matrix.cons_val_zero, dual_mul_inv,
    inl_inv_eq]
  linear_combination ((ascPochhammer (DualNumber ℝ) k).eval a * inl ((k ! : ℝ)⁻¹)) *
    ascPochhammer_b_sub_r_ratio (r := r) (k := k) hb0 hb
private lemma isDualPowerSeriesConvOn_confluent_alt (a b : DualNumber ℝ)
    (hb : ∀ m : ℕ, b.fst ≠ -(m : ℝ)) (R : ℝ) : IsDualPowerSeriesConvOn
      (fun k : ℕ ↦ dualHypergeomCoeff ![a] ![b] k * (-1 : DualNumber ℝ) ^ k) R := by
  rw [show (fun k : ℕ ↦ dualHypergeomCoeff ![a] ![b] k * (-1 : DualNumber ℝ) ^ k) =
      fun k ↦ dualHypergeomCoeff ![a] ![b] k * inl ((-1 : ℝ) ^ k) from
    funext fun k ↦ by congr 1; rw [← inl_pow]; simp]
  intro s hs0 hsR; have h := dualConfluent_isDualPowerSeriesConvOn a b hb R s hs0 hsR
  exact ⟨by simpa [abs_mul, abs_pow] using h.1, by simpa [abs_mul, abs_pow] using h.2⟩
private lemma dualPowerSeries_confluent_alt (a b x : DualNumber ℝ) : dualPowerSeries
      (fun k : ℕ ↦ dualHypergeomCoeff ![a] ![b] k * (-1 : DualNumber ℝ) ^ k) x =
    dualConfluent a b (-x) := by apply TrivSqZeroExt.ext <;>
    (simp only [dualPowerSeries_fst, dualConfluent_fst, dualPowerSeries_snd, dualConfluent_snd];
     exact tsum_congr fun k ↦ by rw [neg_eq_neg_one_mul x, mul_pow]; congr 1; ring)
private lemma iteratedDualDeriv_dualPowDual_mul_series_const (r : ℕ) (γ C : DualNumber ℝ)
    {d e : ℕ → DualNumber ℝ} (hd : ∀ R : ℝ, IsDualPowerSeriesConvOn d R)
    (he : ∀ R : ℝ, IsDualPowerSeriesConvOn e R) (hcoeff : ∀ k : ℕ, d k * (ascPochhammer ℝ[ε] r).eval
      (γ + (k : DualNumber ℝ) + 1 - r) = C * e k) {x : DualNumber ℝ} (hx : 0 < x.fst) :
    iteratedDualDeriv r (fun y ↦ dualPowDual y γ * dualPowerSeries d y) x =
      C * dualPowDual x (γ - (r : DualNumber ℝ)) * dualPowerSeries e x := by
  rw [iteratedDualDeriv_dualPowDual_mul_series r γ hd hx, funext hcoeff,
    dualPowerSeries_const_mul _ _ x ((he (dualAbs x + 1)).summable_terms (by linarith)).1
      ((he (dualAbs x + 1)).summable_terms (by linarith)).2]; ring
private lemma iteratedDualDeriv_exp_neg_rpow_mul_confluent (r : ℕ) (γ C a b a' b' : DualNumber ℝ)
    (hb : ∀ m : ℕ, b.fst ≠ -(m : ℝ)) (hb' : ∀ m : ℕ, b'.fst ≠ -(m : ℝ))
    (hcoeff : ∀ k : ℕ, dualHypergeomCoeff ![b - a] ![b] k *
      (ascPochhammer (DualNumber ℝ) r).eval (γ + (k : DualNumber ℝ) + 1 - r) =
      C * dualHypergeomCoeff ![a'] ![b'] k) {x : DualNumber ℝ} (hx : 0 < x.fst) :
    iteratedDualDeriv r (fun y ↦ dualExp (-y) * dualPowDual y γ * dualConfluent a b y) x =
      C * dualPowDual x (γ - (r : DualNumber ℝ)) * dualConfluent a' b' (-x) := by
  rw [show (fun y ↦ dualExp (-y) * dualPowDual y γ * dualConfluent a b y) =
      fun y ↦ dualPowDual y γ * dualPowerSeries
        (fun k : ℕ ↦ dualHypergeomCoeff ![b - a] ![b] k * (-1 : DualNumber ℝ) ^ k) y from
      funext fun y ↦ by rw [mul_comm (dualExp (-y)), mul_assoc,
        dualConfluent_kummer_transform a b hb y, dualPowerSeries_confluent_alt],
    iteratedDualDeriv_dualPowDual_mul_series_const r γ C
      (isDualPowerSeriesConvOn_confluent_alt (b - a) b hb)
      (isDualPowerSeriesConvOn_confluent_alt a' b' hb')
      (fun k ↦ by linear_combination (-1 : DualNumber ℝ) ^ k * hcoeff k) hx,
    dualPowerSeries_confluent_alt]
/-- Differential formula 2 (TeX L584). -/
theorem iteratedDualDeriv_rpow_a_mul_dualConfluent (r : ℕ) (a b : DualNumber ℝ)
    (hb : ∀ m : ℕ, b.fst ≠ -(m : ℝ)) {x : DualNumber ℝ} (hx : 0 < x.fst) :
    iteratedDualDeriv r (fun y ↦ dualPowDual y (a + r - 1) * dualConfluent a b y) x =
      (ascPochhammer ℝ[ε] r).eval a * dualPowDual x (a - 1) * dualConfluent (a + r) b x := by
  have h1 := iteratedDualDeriv_dualPowDual_mul_series_const r (a + r - 1)
    ((ascPochhammer (DualNumber ℝ) r).eval a) (dualConfluent_isDualPowerSeriesConvOn a b hb)
    (dualConfluent_isDualPowerSeriesConvOn (a + r) b hb) (fun k ↦ by
      convert dualConfluent_coeff_add_poch r a b k using 3; ring) hx
  simpa only [dualConfluent_def, dualHypergeom_eq_dualPowerSeries,
    show a + r - 1 - (r : DualNumber ℝ) = a - 1 by ring] using h1
/-- Differential formula 3 (TeX L586). -/
theorem iteratedDualDeriv_rpow_b_mul_dualConfluent (r : ℕ) (a b : DualNumber ℝ)
    (hb : ∀ m : ℕ, (b - (r : DualNumber ℝ)).fst ≠ -(m : ℝ)) {x : DualNumber ℝ} (hx : 0 < x.fst) :
    iteratedDualDeriv r (fun y ↦ dualPowDual y (b - 1) * dualConfluent a b y) x =
      (-1 : DualNumber ℝ) ^ r * (ascPochhammer (DualNumber ℝ) r).eval (1 - b) *
        dualPowDual x (b - 1 - r) * dualConfluent a (b - r) x := by
  have hb0 := hb_of_sub_nat hb
  exact iteratedDualDeriv_dualPowDual_mul_series_const r (b - 1)
    ((-1 : DualNumber ℝ) ^ r * (ascPochhammer (DualNumber ℝ) r).eval (1 - b))
    (dualConfluent_isDualPowerSeriesConvOn a b hb0)
    (dualConfluent_isDualPowerSeriesConvOn a (b - r) hb) (fun k ↦ by
      rw [show b - 1 + (k : DualNumber ℝ) + 1 - r = (b - r) + (k : DualNumber ℝ) by ring]
      exact dualConfluent_coeff_sub_poch r a b hb0 hb k) hx
/-- Differential formula 4 (TeX L588). -/
theorem iteratedDualDeriv_exp_neg_mul_dualConfluent (r : ℕ) (a b : DualNumber ℝ)
    (hb : ∀ m : ℕ, b.fst ≠ -(m : ℝ)) (x : DualNumber ℝ) :
    iteratedDualDeriv r (fun y ↦ dualExp (-y) * dualConfluent a b y) x =
      dualDiv ((-1 : DualNumber ℝ) ^ r * (ascPochhammer (DualNumber ℝ) r).eval (b - a))
        ((ascPochhammer (DualNumber ℝ) r).eval b) * dualConfluent (b - a + r) (b + r) (-x) := by
  rw [show (fun y ↦ dualExp (-y) * dualConfluent a b y) =
      fun y ↦ dualPowerSeries (dualHypergeomCoeff ![b - a] ![b]) (-y) from
      funext fun y ↦ dualConfluent_kummer_transform a b hb y,
    iteratedDualDeriv_dualPowerSeries_comp_neg r
      (dualConfluent_isDualPowerSeriesConvOn (b - a) b hb) x,
    show dualPowerSeries (dualHypergeomCoeff ![b - a] ![b]) = dualConfluent (b - a) b from rfl,
    iteratedDualDeriv_dualConfluent r (b - a) b hb (-x)]; simp only [dualDiv_def]; ring
/-- Differential formula 5 (TeX L590). -/
theorem iteratedDualDeriv_exp_neg_rpow_ba_mul_dualConfluent (r : ℕ) (a b : DualNumber ℝ)
    (hb : ∀ m : ℕ, b.fst ≠ -(m : ℝ)) {x : DualNumber ℝ} (hx : 0 < x.fst) :
    iteratedDualDeriv r (fun y ↦
        dualExp (-y) * dualPowDual y (b - a + r - 1) * dualConfluent a b y) x =
      (ascPochhammer (DualNumber ℝ) r).eval (b - a) *
        dualPowDual x (b - a - 1) * dualConfluent (b - a + r) b (-x) := by
  have h1 := iteratedDualDeriv_exp_neg_rpow_mul_confluent r (b - a + r - 1)
    ((ascPochhammer (DualNumber ℝ) r).eval (b - a)) a b (b - a + r) b hb hb (fun k ↦ by
      convert dualConfluent_coeff_add_poch r (b - a) b k using 3; ring) hx
  simpa only [show b - a + r - 1 - (r : DualNumber ℝ) = b - a - 1 by ring] using h1
/-- Differential formula 6 (TeX L592). -/
theorem iteratedDualDeriv_exp_neg_rpow_b_mul_dualConfluent (r : ℕ) (a b : DualNumber ℝ)
    (hb : ∀ m : ℕ, (b - (r : DualNumber ℝ)).fst ≠ -(m : ℝ)) {x : DualNumber ℝ} (hx : 0 < x.fst) :
    iteratedDualDeriv r (fun y ↦ dualExp (-y) * dualPowDual y (b - 1) * dualConfluent a b y) x =
      (-1 : DualNumber ℝ) ^ r * (ascPochhammer (DualNumber ℝ) r).eval (1 - b) *
        dualPowDual x (b - r - 1) * dualConfluent (b - a) (b - r) (-x) := by
  have hb0 := hb_of_sub_nat hb; rw [show b - (r : DualNumber ℝ) - 1 = (b - 1) - r by ring]
  exact iteratedDualDeriv_exp_neg_rpow_mul_confluent r (b - 1)
    ((-1 : DualNumber ℝ) ^ r * (ascPochhammer (DualNumber ℝ) r).eval (1 - b))
    a b (b - a) (b - r) hb0 hb (fun k ↦ by
      rw [show b - 1 + (k : DualNumber ℝ) + 1 - r = (b - r) + (k : DualNumber ℝ) by ring]
      exact dualConfluent_coeff_sub_poch r (b - a) b hb0 hb k) hx
/-! ### 5. Three Contiguous Relations for `{}_1F_1` (TeX L596–600) -/
private lemma dualPowerSeries_linear_comb {c d e : ℕ → DualNumber ℝ} {R : ℝ}
    (hc : IsDualPowerSeriesConvOn c R) (hd : IsDualPowerSeriesConvOn d R)
    (α β : DualNumber ℝ) (hrel : ∀ m : ℕ, e m = α * c m + β * d m)
    {x : DualNumber ℝ} (hx : dualAbs x < R) :
    dualPowerSeries e x = α * dualPowerSeries c x + β * dualPowerSeries d x := by
  rw [funext hrel, ← dualPowerSeries_add (by simpa [mul_comm] using hc.mul_linear 0 α)
      (by simpa [mul_comm] using hd.mul_linear 0 β) hx,
    dualPowerSeries_const_mul α c x (hc.summable_terms hx).1 (hc.summable_terms hx).2,
    dualPowerSeries_const_mul β d x (hd.summable_terms hx).1 (hd.summable_terms hx).2]
private lemma dualConfluent_contig_hb_rel {b : DualNumber ℝ}
    (hb : ∀ m : ℕ, b.fst ≠ -(m : ℝ)) (m : ℕ) :
    b * ((ascPochhammer (DualNumber ℝ) (m + 1)).eval b * inl (((m + 1)! : ℕ) : ℝ))⁻¹ =
    ((ascPochhammer ℝ[ε] m).eval (b + 1) * inl (m ! : ℝ))⁻¹ * inl (((m + 1 : ℕ) : ℝ)⁻¹) := by
  have hb_succ : (ascPochhammer ℝ[ε] (m + 1)).eval b = b * (ascPochhammer ℝ[ε] m).eval (b + 1) := by
    simpa using congrArg (Polynomial.eval b) (ascPochhammer_succ_left (DualNumber ℝ) m)
  rw [hb_succ, show (inl (((m + 1)! : ℕ) : ℝ) : DualNumber ℝ) =
      inl (m ! : ℝ) * inl ((m + 1 : ℕ) : ℝ) by
    rw [← inl_mul, Nat.factorial_succ, Nat.cast_mul, mul_comm],
    dual_mul_inv, dual_mul_inv, dual_mul_inv, dual_mul_inv]; simp_rw [inl_inv_eq]
  linear_combination (((ascPochhammer (DualNumber ℝ) m).eval (b + 1))⁻¹ *
    inl ((m ! : ℝ)⁻¹) * inl (((m + 1 : ℕ) : ℝ)⁻¹)) * mul_inv_of_fst_ne_zero (by simpa using hb 0)
private lemma dualConfluent_shift_series_rel {a a₁ a₂ b α β γ δ : DualNumber ℝ}
    (hb : ∀ m : ℕ, b.fst ≠ -(m : ℝ)) (hαβ : α = β)
    (hstep : ∀ m : ℕ, α * dualHypergeomCoeff ![a] ![b] (m + 1) +
        γ * dualHypergeomCoeff ![a] ![b] m =
      β * dualHypergeomCoeff ![a₁] ![b] (m + 1) + δ * dualHypergeomCoeff ![a₂] ![b + 1] m)
    (x : DualNumber ℝ) : (α + γ * x) * dualConfluent a b x =
      β * dualConfluent a₁ b x + δ * x * dualConfluent a₂ (b + 1) x := by
  have hc0 := dualConfluent_isDualPowerSeriesConvOn a b hb (dualAbs x + 1)
  have hc1 := dualConfluent_isDualPowerSeriesConvOn a₁ b hb (dualAbs x + 1)
  have hc2 := dualConfluent_isDualPowerSeriesConvOn a₂ (b + 1)
    (by simpa using hb_add_nat hb 1) (dualAbs x + 1)
  change (α + γ * x) * dualPowerSeries (dualHypergeomCoeff ![a] ![b]) x =
    β * dualPowerSeries (dualHypergeomCoeff ![a₁] ![b]) x +
      δ * x * dualPowerSeries (dualHypergeomCoeff ![a₂] ![b + 1]) x
  conv_lhs =>
    rw [show (α + γ * x) * dualPowerSeries (dualHypergeomCoeff ![a] ![b]) x =
        α * dualPowerSeries (dualHypergeomCoeff ![a] ![b]) x +
          γ * x * dualPowerSeries (dualHypergeomCoeff ![a] ![b]) x by ring]
    enter [1]; rw [dualPowerSeries_eq_zero_add_x_mul hc0 (by linarith)]
  conv_rhs => rw [dualPowerSeries_eq_zero_add_x_mul hc1 (by linarith)]
  simp only [dualHypergeomCoeff_zero]
  have hcomb := dualPowerSeries_linear_comb (isDualPowerSeriesConvOn_shift_one hc1) hc2
    β δ hstep (x := x) (by linarith)
  rw [dualPowerSeries_linear_comb (isDualPowerSeriesConvOn_shift_one hc0) hc0
    α γ (fun _ ↦ rfl) (x := x) (by linarith)] at hcomb; linear_combination hαβ + x * hcomb
/-- Contiguous relation 1 (TeX L596). -/
theorem dualConfluent_contig_one (a b : DualNumber ℝ)
    (hb : ∀ m : ℕ, (b - 1).fst ≠ -(m : ℝ)) (x : DualNumber ℝ) : (a - b + 1) * dualConfluent a b x =
      a * dualConfluent (a + 1) b x - (b - 1) * dualConfluent a (b - 1) x := by
  have hb0 := hb_of_sub_nat (k := 1) (by simpa using hb)
  have hlin := dualPowerSeries_linear_comb
    (e := fun k ↦ (a - b + 1) * dualHypergeomCoeff ![a] ![b] k)
    (dualConfluent_isDualPowerSeriesConvOn (a + 1) b hb0 (dualAbs x + 1))
    (dualConfluent_isDualPowerSeriesConvOn a (b - 1) hb (dualAbs x + 1)) a (-(b - 1)) (fun k ↦ by
      have hb_inv := dual_mul_inv_eq_of_mul_eq (dualAscPochhammer_fst_ne_zero hb k)
        (dualAscPochhammer_fst_ne_zero hb0 k) (by simpa [sub_add_cancel] using
          (eval_ascPochhammer_succ_left (b - 1) k).symm : (ascPochhammer (DualNumber ℝ) k).eval
            (b - 1) * (b - 1 + (k : DualNumber ℝ)) = (b - 1) * (ascPochhammer ℝ[ε] k).eval b)
      simp only [dualHypergeomCoeff_eq, Fin.prod_univ_one, Matrix.cons_val_zero, dual_mul_inv,
        inl_inv_eq]
      linear_combination (((ascPochhammer (DualNumber ℝ) k).eval b)⁻¹ * inl ((k ! : ℝ)⁻¹)) *
          (eval_ascPochhammer_succ_left a k).symm +
        ((ascPochhammer ℝ[ε] k).eval a * inl ((k ! : ℝ)⁻¹)) * hb_inv) (x := x) (by linarith)
  rw [dualPowerSeries_const_mul (a - b + 1) (dualHypergeomCoeff ![a] ![b]) x
    ((dualConfluent_isDualPowerSeriesConvOn a b hb0 (dualAbs x + 1)).summable_terms
      (by linarith)).1
    ((dualConfluent_isDualPowerSeriesConvOn a b hb0 (dualAbs x + 1)).summable_terms
      (by linarith)).2] at hlin
  change (a - b + 1) * dualConfluent a b x =
    a * dualConfluent (a + 1) b x + -(b - 1) * dualConfluent a (b - 1) x at hlin
  linear_combination hlin
/-- Contiguous relation 2 (TeX L598). -/
theorem dualConfluent_contig_two (a b : DualNumber ℝ)
    (hb : ∀ m : ℕ, b.fst ≠ -(m : ℝ)) (x : DualNumber ℝ) : b * (a + x) * dualConfluent a b x =
      a * b * dualConfluent (a + 1) b x - (a - b) * x * dualConfluent a (b + 1) x := by
  have hrel := dualConfluent_shift_series_rel (a := a) (a₁ := a + 1) (a₂ := a) (b := b)
    (α := b * a) (β := a * b) (γ := b) (δ := -(a - b)) hb (mul_comm b a) (fun m ↦ by
      let Pa := (ascPochhammer (DualNumber ℝ) m).eval a
      let Pb1 := (ascPochhammer (DualNumber ℝ) m).eval (b + 1)
      let im : DualNumber ℝ := inl (m ! : ℝ)
      let im1 : DualNumber ℝ := inl (((m + 1 : ℕ) : ℝ)⁻¹)
      have hb_succ : (ascPochhammer (DualNumber ℝ) (m + 1)).eval b = b * Pb1 := by
        simpa using congrArg (Polynomial.eval b) (ascPochhammer_succ_left (DualNumber ℝ) m)
      have hb_rel2 : b * ((ascPochhammer (DualNumber ℝ) m).eval b * im)⁻¹ =
          (Pb1 * im)⁻¹ * (b + (m : DualNumber ℝ)) := by
        rw [dual_mul_inv, dual_mul_inv]
        linear_combination im⁻¹ * dual_mul_inv_eq_of_mul_eq (dualAscPochhammer_fst_ne_zero hb m)
          (dualAscPochhammer_fst_ne_zero (by simpa using hb_add_nat hb 1) m)
          (hb_succ.symm.trans (ascPochhammer_succ_eval m b)).symm
      have hpoly : a * ((a + (m : DualNumber ℝ)) * im1) + (b + (m : DualNumber ℝ)) =
          (a + (m : DualNumber ℝ)) * (a + ((m + 1 : ℕ) : DualNumber ℝ)) * im1 - (a - b) := by
        linear_combination (a + (m : DualNumber ℝ)) * (inl_nat_mul_inv (m + 1) (by positivity)).symm
      have ha_succ : a * (ascPochhammer (DualNumber ℝ) (m + 1)).eval (a + 1) =
          Pa * (a + (m : DualNumber ℝ)) * (a + ((m + 1 : ℕ) : DualNumber ℝ)) := by
        simpa [ascPochhammer_succ_eval] using eval_ascPochhammer_succ_left a (m + 1)
      simp only [dualHypergeomCoeff_eq, Fin.prod_univ_one, Matrix.cons_val_zero]
      rw [ascPochhammer_succ_eval]
      linear_combination -((a + (m : DualNumber ℝ)) * ((m + 1 : ℕ) : DualNumber ℝ) *
          (ascPochhammer (DualNumber ℝ) m).eval a) * dualConfluent_contig_hb_rel hb m +
        Pa * hb_rel2 + (Pa * (Pb1 * im)⁻¹) * hpoly -
        (b * ((ascPochhammer ℝ[ε] (m + 1)).eval b * inl (((m + 1)! : ℕ) : ℝ))⁻¹) * ha_succ) x
  linear_combination hrel
/-- Contiguous relation 3 (TeX L600). -/
theorem dualConfluent_contig_three (a b : DualNumber ℝ)
    (hb : ∀ m : ℕ, b.fst ≠ -(m : ℝ)) (x : DualNumber ℝ) : b * dualConfluent a b x =
      b * dualConfluent (a - 1) b x + x * dualConfluent a (b + 1) x := by
  have hrel := dualConfluent_shift_series_rel (a := a) (a₁ := a - 1) (a₂ := a) (b := b)
    (α := b) (β := b) (γ := 0) (δ := 1) hb rfl (fun m ↦ by
      let Pa := (ascPochhammer (DualNumber ℝ) m).eval a
      let Pb1 := (ascPochhammer (DualNumber ℝ) m).eval (b + 1)
      have hbr := dualConfluent_contig_hb_rel hb m
      have hcast : ((m + 1 : ℕ) : DualNumber ℝ) = (m : DualNumber ℝ) + 1 := by push_cast; ring
      have ha1_succ : (ascPochhammer (DualNumber ℝ) (m + 1)).eval (a - 1) = (a - 1) * Pa := by
        simpa [sub_add_cancel] using
          congrArg (Polynomial.eval (a - 1)) (ascPochhammer_succ_left (DualNumber ℝ) m)
      simp only [dualHypergeomCoeff_eq, Fin.prod_univ_one, Matrix.cons_val_zero, zero_mul, add_zero,
        one_mul]
      rw [ascPochhammer_succ_eval, ha1_succ]
      linear_combination (Pa * (a + (m : DualNumber ℝ))) * hbr - ((a - 1) * Pa) * hbr +
        (Pa * (Pb1 * inl (m ! : ℝ))⁻¹) * (inl_nat_mul_inv (m + 1) (by positivity) -
          inl (((m + 1 : ℕ) : ℝ)⁻¹) * hcast)) x
  linear_combination hrel
/-! ### 6. Five Integral Representations of `{}_1F_1` (TeX L604–608) -/
private noncomputable def dualSetIntegral (s : Set ℝ) (f : ℝ → DualNumber ℝ) : DualNumber ℝ :=
  inl (∫ u in s, (f u).fst) + inr (∫ u in s, (f u).snd)
private lemma dualPowDual_inl_mul {r : ℝ} (hr : 0 < r) {x : DualNumber ℝ} (hx : 0 < x.fst)
    (c : DualNumber ℝ) : dualPowDual (inl r * x) c = rpowDual r c * dualPowDual x c := by
  rw [dualPowDual_eq_dualExp (by simp [mul_pos hr hx]),
    show dualLog (inl r * x) = inl (Real.log r) + dualLog x by
      rw [← show dualExp (inl (Real.log r) + dualLog x) = inl r * x by
        rw [dualExp_add, dualExp_inl, Real.exp_log hr, dualExp_dualLog hx], dualLog_dualExp],
    mul_add, dualExp_add, rpowDual_eq_dualExp hr, dualPowDual_eq_dualExp hx]
private lemma rpowDual_div_base {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (c : DualNumber ℝ) :
    rpowDual (r / s) c = rpowDual r c * rpowDual s (-c) := by
  rw [rpowDual_eq_dualExp (div_pos hr hs), Real.log_div hr.ne' hs.ne', inl_sub, mul_sub,
    sub_eq_add_neg, dualExp_add, rpowDual_eq_dualExp hr, rpowDual_eq_dualExp hs, neg_mul]
private lemma rpowDual_add_exp {r : ℝ} (hr : 0 < r) (c d : DualNumber ℝ) :
    rpowDual r c * rpowDual r d = rpowDual r (c + d) := by
  simp only [rpowDual_eq_dualExp hr, ← dualExp_add, add_mul]
private lemma dualSetIntegral_congr {s : Set ℝ} (hs : MeasurableSet s) {f g : ℝ → DualNumber ℝ}
    (h : ∀ u ∈ s, f u = g u) : dualSetIntegral s f = dualSetIntegral s g := by
  simp only [dualSetIntegral]; rw [setIntegral_congr_fun hs fun u hu ↦ congrArg fst (h u hu),
    setIntegral_congr_fun hs fun u hu ↦ congrArg snd (h u hu)]
private lemma dualSetIntegral_const_mul {s : Set ℝ} (A : DualNumber ℝ) {f : ℝ → DualNumber ℝ}
    (hf1 : IntegrableOn (fun v ↦ (f v).fst) s) (hf2 : IntegrableOn (fun v ↦ (f v).snd) s) :
    dualSetIntegral s (fun v ↦ A * f v) = A * dualSetIntegral s f := by
  simp only [dualSetIntegral]; simp_rw [dual_fst_mul A, dual_snd_mul A]
  rw [integral_const_mul, integral_add (hf2.const_mul _) (hf1.const_mul _),
    integral_const_mul, integral_const_mul]; ext <;> simp
private lemma integral_Ioo_neg_one_one_comp_half_sub (g : ℝ → ℝ) :
    (∫ v in Ioo (-1 : ℝ) 1, g ((1 - v) / 2)) = 2 * ∫ u in Ioo (0 : ℝ) 1, g u := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le zero_le_one]
  have hsub := intervalIntegral.integral_comp_sub_left (fun t ↦ g (t / 2)) (1 : ℝ)
    (a := (-1 : ℝ)) (b := 1); norm_num at hsub
  have h2 := intervalIntegral.integral_comp_mul_left g (show (2 : ℝ)⁻¹ ≠ 0 by norm_num)
    (a := (0 : ℝ)) (b := 2)
  simp only [smul_eq_mul, inv_inv, mul_zero, inv_mul_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)] at h2
  rw [show (∫ v in (-1 : ℝ)..1, g ((1 - v) / 2)) = ∫ t in (0 : ℝ)..2, g ((2 : ℝ)⁻¹ * t) by
    simpa [div_eq_inv_mul] using hsub, ← h2]
private lemma integrableOn_Ioo_neg_one_one_comp_half_sub {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo (0 : ℝ) 1)) :
    IntegrableOn (fun v : ℝ ↦ f ((1 - v) / 2)) (Ioo (-1 : ℝ) 1) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have h02 : IntervalIntegrable (fun t : ℝ ↦ f (1 / 2 * t)) volume 0 2 := by
    have h := ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hf).comp_mul_left
      (c := (2 : ℝ)⁻¹); norm_num at h; exact h
  have h11 := h02.comp_sub_left (1 : ℝ); norm_num at h11
  exact h11.symm.congr fun v _ ↦ by congr 1; ring
private lemma integrableOn_rpow_mul_one_sub_rpow_mul_abs_log_left {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    IntegrableOn (fun u : ℝ ↦ u ^ (α - 1) * (1 - u) ^ (β - 1) * |Real.log u|) (Ioo 0 1) := by
  refine ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr
    ⟨(by positivity : 0 < α / 4), hβ⟩).const_mul (4 / α)).mono'
    (Measurable.aestronglyMeasurable (by measurability)) ?_
  rw [ae_restrict_iff' measurableSet_Ioo]; refine Filter.Eventually.of_forall fun u hu ↦ ?_
  have hw0 : 0 ≤ u ^ (α - 1) * (1 - u) ^ (β - 1) :=
    mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)
  have hlog : |Real.log u| ≤ (4 / α) * u ^ (-(α / 4)) := by
    have h0 := Real.neg_rpow_div_le_log hu.1.le (show 0 < α / 4 by positivity); rw [neg_div] at h0
    rw [abs_of_neg (Real.log_neg hu.1 hu.2)]; linarith [show (4 / α) * u ^ (-(α / 4)) =
      u ^ (-(α / 4)) / (α / 4) by ring]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0, abs_abs]
  refine (mul_le_mul_of_nonneg_left hlog hw0).trans ?_
  rw [show u ^ (α - 1) * (1 - u) ^ (β - 1) * ((4 / α) * u ^ (-(α / 4))) =
    (4 / α) * ((u ^ (α - 1) * u ^ (-(α / 4))) * (1 - u) ^ (β - 1)) by ring, ← Real.rpow_add hu.1]
  have hle : u ^ (α - 1 + -(α / 4)) ≤ u ^ (α / 4 - 1) :=
    Real.rpow_le_rpow_of_exponent_ge hu.1 hu.2.le (by linarith)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)) (by positivity)
private lemma integrableOn_rpow_mul_one_sub_rpow_mul_abs_log_right {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    IntegrableOn (fun u : ℝ ↦ u ^ (α - 1) * (1 - u) ^ (β - 1) * |Real.log (1 - u)|) (Ioo 0 1) := by
  have hR := (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
    (integrableOn_rpow_mul_one_sub_rpow_mul_abs_log_left hβ hα)).comp_sub_left 1).symm
  rw [sub_self, sub_zero] at hR
  exact IntegrableOn.congr_fun ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hR)
    (fun u _ ↦ by simp only [sub_sub_cancel]; ring) measurableSet_Ioo
private lemma integrableOn_confluent_integrand {a b : DualNumber ℝ}
    (ha : 0 < a.fst) (hba : 0 < (b - a).fst) (x : DualNumber ℝ) : IntegrableOn (fun u : ℝ ↦
      (rpowDual u (a - 1) * rpowDual (1 - u) (b - a - 1) * dualExp (inl u * x)).fst)
      (Ioo 0 1) ∧ IntegrableOn (fun u : ℝ ↦
      (rpowDual u (a - 1) * rpowDual (1 - u) (b - a - 1) * dualExp (inl u * x)).snd) (Ioo 0 1) := by
  have h0 : IntegrableOn (fun u : ℝ ↦ u ^ (a.fst - 1) * (1 - u) ^ ((b - a).fst - 1))
      (Ioo 0 1) := TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha, hba⟩
  have hw0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ u ^ (a.fst - 1) * (1 - u) ^ ((b - a).fst - 1) :=
    fun u hu ↦ mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)
  have hexp_le : ∀ u ∈ Ioo (0 : ℝ) 1, Real.exp (u * x.fst) ≤ Real.exp |x.fst| := fun u hu ↦
    Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (le_abs_self _) hu.1.le).trans
      (by nlinarith [hu.2, abs_nonneg x.fst]))
  refine ⟨(h0.const_mul (Real.exp |x.fst|)).mono'
      (Measurable.aestronglyMeasurable (by measurability)) ?_,
    ((((integrableOn_rpow_mul_one_sub_rpow_mul_abs_log_left ha hba).const_mul |a.snd|).add
        ((integrableOn_rpow_mul_one_sub_rpow_mul_abs_log_right ha hba).const_mul
          |(b - a).snd|)).add (h0.const_mul |x.snd|)).const_mul (Real.exp |x.fst|) |>.mono'
      (Measurable.aestronglyMeasurable (by measurability)) ?_⟩
  · rw [ae_restrict_iff' measurableSet_Ioo]; refine Filter.Eventually.of_forall fun u hu ↦ ?_
    have hw_u : 0 ≤ u ^ ((a - 1).fst) * (1 - u) ^ ((b - a - 1).fst) := by
      simpa only [dual_fst_sub, fst_one] using hw0 u hu
    simp only [dual_fst_mul, rpowDual_fst, dualExp_fst, fst_inl, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hw_u (Real.exp_pos _).le)]
    exact (mul_le_mul_of_nonneg_left (hexp_le u hu) hw_u).trans_eq (mul_comm _ _)
  · rw [ae_restrict_iff' measurableSet_Ioo]; refine Filter.Eventually.of_forall fun u hu ↦ ?_
    have hw_u := hw0 u hu; have hexp_u := hexp_le u hu
    have hlin : |a.snd * Real.log u + (b - a).snd * Real.log (1 - u) + u * x.snd| ≤
        |a.snd| * |Real.log u| + |(b - a).snd| * |Real.log (1 - u)| + |x.snd| := by
      have h1 := abs_add_le (a.snd * Real.log u) ((b - a).snd * Real.log (1 - u))
      have h2 := abs_add_le (a.snd * Real.log u + (b - a).snd * Real.log (1 - u)) (u * x.snd)
      simp only [abs_mul, abs_of_pos hu.1] at h1 h2; nlinarith [hu.2, abs_nonneg x.snd]
    rw [Real.norm_eq_abs, show (rpowDual u (a - 1) * rpowDual (1 - u) (b - a - 1) *
        dualExp (inl u * x)).snd = u ^ (a.fst - 1) * (1 - u) ^ ((b - a).fst - 1) *
        Real.exp (u * x.fst) * (a.snd * Real.log u + (b - a).snd * Real.log (1 - u) + u * x.snd) by
      simp only [dual_snd_mul, dual_fst_mul, rpowDual_fst, rpowDual_snd, dualExp_fst, dualExp_snd,
        fst_inl, snd_inl, dual_fst_sub, dual_snd_sub, fst_one, snd_one, sub_zero, zero_mul,
        add_zero]; ring, abs_mul, abs_mul, abs_of_nonneg hw_u, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_left hlin (mul_nonneg hw_u (Real.exp_pos _).le)).trans ?_
    dsimp only [Pi.add_apply]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hexp_le u hu) hw_u)
      (by positivity : 0 ≤ |a.snd| * |Real.log u| + |(b - a).snd| * |Real.log (1 - u)| +
        |x.snd|)).trans_eq (by ring)
/-- First integral representation of `{}_1F_1` (TeX L604) on `(0, 1)`. -/
theorem dualConfluent_eq_integral_Ioo {a b : DualNumber ℝ} (ha : 0 < a.fst)
    (hab : a.fst < b.fst) (x : DualNumber ℝ) : dualConfluent a b x =
      dualDiv (dualGamma b) (dualGamma a * dualGamma (b - a)) * (inl (∫ u in Set.Ioo (0 : ℝ) 1,
            (rpowDual u (a - 1) * rpowDual (1 - u) (b - a - 1) * dualExp (inl u * x)).fst) +
          inr (∫ u in Set.Ioo (0 : ℝ) 1,
            (rpowDual u (a - 1) * rpowDual (1 - u) (b - a - 1) * dualExp (inl u * x)).snd)) := by
  have h := dualHypergeom_eq_integral_Ioo (p := 0) (q := 0) (Nat.zero_le 1) ![a] ![b]
    (by simpa using ha) (by simpa [sub_pos] using hab)
    (fun j ↦ Fin.elim0 j) (Or.inl le_rfl) (x := x)
  simp_rw [show ∀ y : DualNumber ℝ, dualHypergeom (Fin.tail (![a] : Fin 1 → DualNumber ℝ))
      (Fin.tail (![b] : Fin 1 → DualNumber ℝ)) y = dualExp y from fun y ↦ by
    rw [Subsingleton.elim (Fin.tail (![a] : Fin 1 → DualNumber ℝ)) ![],
      Subsingleton.elim (Fin.tail (![b] : Fin 1 → DualNumber ℝ)) ![], dualHypergeom_zero_zero]] at h
  simpa [dualConfluent_def] using h
/-- Second integral representation of `{}_1F_1` (TeX L605) along `v(u) = u \, \widehat{x}`. -/
theorem dualConfluent_eq_integral_segment {a b x : DualNumber ℝ} (ha : 0 < a.fst)
    (hab : a.fst < b.fst) (hx : 0 < x.fst) : dualConfluent a b x =
      dualDiv (dualGamma b) (dualGamma a * dualGamma (b - a)) * dualPowDual x (1 - b) *
        (inl (∫ u in Set.Ioo (0 : ℝ) 1,
            (dualPowDual (inl u * x) (a - 1) * dualPowDual (x - inl u * x) (b - a - 1) *
              dualExp (inl u * x) * x).fst) + inr (∫ u in Set.Ioo (0 : ℝ) 1,
            (dualPowDual (inl u * x) (a - 1) * dualPowDual (x - inl u * x) (b - a - 1) *
              dualExp (inl u * x) * x).snd)) := by
  let Q := dualPowDual x (1 - b)
  have hQ_inv : Q.fst ≠ 0 := by simp only [Q, dualPowDual_fst]; positivity
  let g : ℝ → DualNumber ℝ := fun u ↦
    rpowDual u (a - 1) * rpowDual (1 - u) (b - a - 1) * dualExp (inl u * x)
  have hcongr' : ∀ u ∈ Ioo (0 : ℝ) 1, dualPowDual (inl u * x) (a - 1) *
      dualPowDual (x - inl u * x) (b - a - 1) * dualExp (inl u * x) * x = Q⁻¹ * g u := fun u hu ↦ by
    have hmul : Q * (dualPowDual (inl u * x) (a - 1) * dualPowDual (x - inl u * x) (b - a - 1) *
        dualExp (inl u * x) * x) = g u := by
      dsimp only [Q, g]; rw [show x - inl u * x = inl (1 - u) * x by ext <;> simp <;> ring,
        dualPowDual_inl_mul hu.1 hx (a - 1), dualPowDual_inl_mul (sub_pos.mpr hu.2) hx (b - a - 1)]
      conv_lhs => enter [2, 2]; rw [← dualPowDual_one_exp hx]
      rw [show dualPowDual x (1 - b) * (rpowDual u (a - 1) * dualPowDual x (a - 1) *
          (rpowDual (1 - u) (b - a - 1) * dualPowDual x (b - a - 1)) * dualExp (inl u * x) *
          dualPowDual x 1) = g u * (dualPowDual x (1 - b) * dualPowDual x (a - 1) *
          dualPowDual x (b - a - 1) * dualPowDual x 1) by dsimp [g]; ring,
        dualPowDual_add_exp hx, dualPowDual_add_exp hx, dualPowDual_add_exp hx,
        show (1 - b) + (a - 1) + (b - a - 1) + 1 = 0 by ring, dualPowDual_eq_dualExp hx,
        zero_mul, dualExp_zero, mul_one]
    rw [← hmul, ← mul_assoc, inv_mul_of_fst_ne_zero hQ_inv, one_mul]
  have hg_int := integrableOn_confluent_integrand ha (sub_pos.mpr hab) x
  change _ = _ * Q * dualSetIntegral (Ioo (0 : ℝ) 1) _
  rw [dualSetIntegral_congr measurableSet_Ioo hcongr',
    dualSetIntegral_const_mul Q⁻¹ hg_int.1 hg_int.2, dualConfluent_eq_integral_Ioo ha hab x]
  change _ * dualSetIntegral (Ioo (0 : ℝ) 1) g = _ * Q * (Q⁻¹ * dualSetIntegral _ g)
  rw [mul_assoc, ← mul_assoc Q, mul_inv_of_fst_ne_zero hQ_inv, one_mul]
/-- Third integral representation of `{}_1F_1` (TeX L606, repaired exponents). -/
theorem dualConfluent_eq_integral_Ioo_neg {a b : DualNumber ℝ} (ha : 0 < a.fst)
    (hab : a.fst < b.fst) (x : DualNumber ℝ) : dualConfluent a b x =
      dualDiv (dualGamma b) (dualGamma a * dualGamma (b - a)) * dualExp x *
        (inl (∫ v in Set.Ioo (0 : ℝ) 1,
            (rpowDual v (b - a - 1) * rpowDual (1 - v) (a - 1) * dualExp (-(inl v * x))).fst) +
          inr (∫ v in Set.Ioo (0 : ℝ) 1,
            (rpowDual v (b - a - 1) * rpowDual (1 - v) (a - 1) * dualExp (-(inl v * x))).snd)) := by
  have hkummer := congrArg (dualExp x * ·) (dualConfluent_kummer_transform a b (fun m _ ↦ by
    have : 0 < b.fst := ha.trans hab; linarith [Nat.cast_nonneg (α := ℝ) m]) x)
  rw [← mul_assoc, dualExp_mul_dualExp_neg, one_mul] at hkummer
  rw [hkummer, dualConfluent_eq_integral_Ioo (a := b - a) (b := b) (sub_pos.mpr hab)
    (by simp; linarith) (-x)]
  simp_rw [show b - (b - a) = a by ring,
    show ∀ v : ℝ, inl v * (-x) = -(inl v * x) from fun _ ↦ by ring]
  rw [mul_comm (dualGamma (b - a)) (dualGamma a)]; ring
/-- Fourth integral representation of `{}_1F_1` (TeX L607) on `(-1, 1)`. -/
theorem dualConfluent_eq_integral_Ioo_symm_neg {a b : DualNumber ℝ} (ha : 0 < a.fst)
    (hab : a.fst < b.fst) (x : DualNumber ℝ) : dualConfluent a b x =
      dualDiv (dualGamma b) (dualGamma a * dualGamma (b - a)) *
        rpowDual 2 (1 - b) * dualExp (inl ((1 : ℝ) / 2) * x) * (inl (∫ v in Set.Ioo (-1 : ℝ) 1,
            (rpowDual ((1 - v) / (1 + v)) (a - 1) * rpowDual (1 + v) (b - 2) *
              dualExp (-(inl ((1 : ℝ) / 2) * inl v * x))).fst) + inr (∫ v in Set.Ioo (-1 : ℝ) 1,
            (rpowDual ((1 - v) / (1 + v)) (a - 1) * rpowDual (1 + v) (b - 2) *
              dualExp (-(inl ((1 : ℝ) / 2) * inl v * x))).snd)) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  let g : ℝ → DualNumber ℝ := fun u ↦
    rpowDual u (a - 1) * rpowDual (1 - u) (b - a - 1) * dualExp (inl u * x)
  let C : DualNumber ℝ := rpowDual 2 (2 - b) * dualExp (inl ((1 : ℝ) / 2) * x)
  have hC_fst : C.fst ≠ 0 := by simp only [C, dual_fst_mul, rpowDual_fst, dualExp_fst]; positivity
  have hh_inv : ∀ v ∈ Ioo (-1 : ℝ) 1, rpowDual ((1 - v) / (1 + v)) (a - 1) *
      rpowDual (1 + v) (b - 2) * dualExp (-(inl ((1 : ℝ) / 2) * inl v * x)) =
      C⁻¹ * g ((1 - v) / 2) := fun v hv ↦ by
    have hm : 0 < 1 - v := by linarith [hv.2]
    have hp : 0 < 1 + v := by linarith [hv.1]
    have hpt : C * (rpowDual ((1 - v) / (1 + v)) (a - 1) * rpowDual (1 + v) (b - 2) *
        dualExp (-(inl ((1 : ℝ) / 2) * inl v * x))) = g ((1 - v) / 2) := by
      dsimp only [C, g]; rw [show 1 - (1 - v) / 2 = (1 + v) / 2 by ring,
        rpowDual_div_base hm hp (a - 1), rpowDual_div_base hm h2 (a - 1),
        rpowDual_div_base hp h2 (b - a - 1),
        ← show rpowDual 2 (-(a - 1)) * rpowDual 2 (-(b - a - 1)) = rpowDual 2 (2 - b) by
          rw [rpowDual_add_exp h2]; congr 1; ring,
        ← show rpowDual (1 + v) (-(a - 1)) * rpowDual (1 + v) (b - 2) =
          rpowDual (1 + v) (b - a - 1) by rw [rpowDual_add_exp hp]; congr 1; ring,
        ← show dualExp (inl ((1 : ℝ) / 2) * x) * dualExp (-(inl ((1 : ℝ) / 2) * inl v * x)) =
          dualExp (inl ((1 - v) / 2) * x) by rw [← dualExp_add]; congr 1; ext <;> simp <;> ring]
      ring
    rw [← hpt, ← mul_assoc, inv_mul_of_fst_ne_zero hC_fst, one_mul]
  have h2_eq : rpowDual 2 (1 - b) * dualExp (inl ((1 : ℝ) / 2) * x) * inl (2 : ℝ) = C := by
    dsimp only [C]; rw [show (inl (2 : ℝ) : DualNumber ℝ) = rpowDual 2 1 by
      ext <;> simp [rpowDual_fst, rpowDual_snd, Real.rpow_one],
      mul_right_comm, rpowDual_add_exp h2]; congr 2; ring
  have hg_int := integrableOn_confluent_integrand ha (sub_pos.mpr hab) x
  change _ = _ * dualSetIntegral (Ioo (-1 : ℝ) 1) _
  rw [dualSetIntegral_congr measurableSet_Ioo hh_inv,
    dualSetIntegral_const_mul C⁻¹ (integrableOn_Ioo_neg_one_one_comp_half_sub hg_int.1)
      (integrableOn_Ioo_neg_one_one_comp_half_sub hg_int.2),
    show dualSetIntegral (Ioo (-1 : ℝ) 1) (fun v ↦ g ((1 - v) / 2)) =
        inl (2 : ℝ) * dualSetIntegral (Ioo (0 : ℝ) 1) g by
      rw [dualSetIntegral, integral_Ioo_neg_one_one_comp_half_sub (fun u ↦ (g u).fst),
        integral_Ioo_neg_one_one_comp_half_sub (fun u ↦ (g u).snd), dualSetIntegral]; ext <;> simp,
    dualConfluent_eq_integral_Ioo ha hab x]
  change _ * dualSetIntegral _ _ = _
  linear_combination (dualDiv (dualGamma b) (dualGamma a * dualGamma (b - a)) *
    dualSetIntegral (Ioo (0 : ℝ) 1) g) * (C⁻¹ * h2_eq.symm + (mul_inv_of_fst_ne_zero hC_fst).symm)
/-- Fifth integral representation of `{}_1F_1` (TeX L608) on `(-1, 1)`. -/
theorem dualConfluent_eq_integral_Ioo_symm_pos {a b : DualNumber ℝ} (ha : 0 < a.fst)
    (hab : a.fst < b.fst) (x : DualNumber ℝ) : dualConfluent a b x =
      dualDiv (dualGamma b) (dualGamma a * dualGamma (b - a)) *
        rpowDual 2 (1 - b) * dualExp (inl ((1 : ℝ) / 2) * x) * (inl (∫ v in Set.Ioo (-1 : ℝ) 1,
            (rpowDual ((1 + v) / (1 - v)) (a - 1) * rpowDual (1 - v) (b - 2) *
              dualExp (inl ((1 : ℝ) / 2) * inl v * x)).fst) + inr (∫ v in Set.Ioo (-1 : ℝ) 1,
            (rpowDual ((1 + v) / (1 - v)) (a - 1) * rpowDual (1 - v) (b - 2) *
              dualExp (inl ((1 : ℝ) / 2) * inl v * x)).snd)) := by
  rw [dualConfluent_eq_integral_Ioo_symm_neg ha hab x]; change _ * dualSetIntegral _ _ = _
  have h1 : ∀ g : ℝ → ℝ, (∫ v in Ioo (-1 : ℝ) 1, g (-v)) = ∫ u in Ioo (-1 : ℝ) 1, g u := fun g ↦ by
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_comp_neg]; simp
  rw [← show ∀ f : ℝ → DualNumber ℝ, dualSetIntegral (Ioo (-1 : ℝ) 1) (fun v ↦ f (-v)) =
      dualSetIntegral (Ioo (-1 : ℝ) 1) f from fun f ↦ by
    simp only [dualSetIntegral]; rw [h1 (fun u ↦ (f u).fst), h1 (fun u ↦ (f u).snd)]]
  congr 1; exact dualSetIntegral_congr measurableSet_Ioo fun v _ ↦ by
    simp only [sub_neg_eq_add, show 1 + -v = 1 - v by ring, neg_neg,
      show inl ((1 : ℝ) / 2) * inl (-v) * x = -(inl ((1 : ℝ) / 2) * inl v * x) by
        rw [inl_neg]; ring]
/-! ### 7. Theorem 7.1: Dual Antiderivatives of `{}_1F_1` (Eqs. (7.22)–(7.25)) -/
private lemma dualDeriv_const_mul' (c : DualNumber ℝ) {F : DualNumber ℝ → DualNumber ℝ}
    {x : DualNumber ℝ} (hF : IsDualDiffAt F x) :
    dualDeriv (fun y ↦ c * F y) x = c * dualDeriv F x := by
  rw [dualDeriv_mul (isDualDiffAt_const c x) hF, dualDeriv_const, zero_mul, zero_add]
private lemma isDualAntiderivOn_dualDiv_mul {f g H : DualNumber ℝ → DualNumber ℝ}
    {U : Set (DualNumber ℝ)} {c : DualNumber ℝ} (hc : c.fst ≠ 0) (C : DualNumber ℝ)
    (hF : ∀ x ∈ U, IsDualDiffAt (fun y ↦ g y * H y) x ∧ dualDeriv (fun y ↦ g y * H y) x = c * f x) :
    IsDualAntiderivOn f (fun x ↦ dualDiv (g x) c * H x + C) U := by
  rw [show (fun x ↦ dualDiv (g x) c * H x + C) = fun x ↦ c⁻¹ * (g x * H x) + C from
    funext fun x ↦ by rw [dualDiv_def]; ring]
  refine IsDualAntiderivOn.add_const (fun x hx ↦ ?_) C; obtain ⟨hd1, hd2⟩ := hF x hx
  rw [dualDeriv_const_mul' c⁻¹ hd1, hd2]; linear_combination f x * inv_mul_of_fst_ne_zero hc
/-- Theorem 7.1, formula 1 (Eq. (7.22), TeX L614). -/
theorem isDualAntiderivOn_dualConfluent (a b : DualNumber ℝ) (ha : (a - 1).fst ≠ 0)
    (hb : ∀ m : ℕ, (b - 1).fst ≠ -(m : ℝ)) (C : DualNumber ℝ) :
    IsDualAntiderivOn (dualConfluent a b)
      (fun x ↦ dualDiv (b - 1) (a - 1) * dualConfluent (a - 1) (b - 1) x + C) Set.univ := by
  refine isDualAntiderivOn_dualDiv_mul ha C fun x _ ↦
    ⟨(isDualDiffAt_const (b - 1) x).mul (isDualDiffAt_dualConfluent (a - 1) (b - 1) hb x), ?_⟩
  have hd := iteratedDualDeriv_dualConfluent 1 (a - 1) (b - 1) hb x
  simp only [iteratedDualDeriv_one, ascPochhammer_one, Polynomial.eval_X, Nat.cast_one,
    sub_add_cancel] at hd
  rw [dualDeriv_const_mul' (b - 1) (isDualDiffAt_dualConfluent (a - 1) (b - 1) hb x), hd,
    dualDiv_def]
  linear_combination ((a - 1) * dualConfluent a b x) *
    mul_inv_of_fst_ne_zero (by simpa using hb 0 : (b - 1).fst ≠ 0)
/-- Theorem 7.1, formula 2 (Eq. (7.23), TeX L615). -/
theorem isDualAntiderivOn_rpow_b_mul_dualConfluent (a b : DualNumber ℝ)
    (hb : ∀ m : ℕ, b.fst ≠ -(m : ℝ)) (C : DualNumber ℝ) :
    IsDualAntiderivOn (fun x ↦ dualPowDual x (b - 1) * dualConfluent a b x)
      (fun x ↦ dualDiv (dualPowDual x b) b * dualConfluent a (b + 1) x + C)
      {x : DualNumber ℝ | 0 < x.fst} := by
  refine isDualAntiderivOn_dualDiv_mul (by simpa using hb 0) C fun x (hx : 0 < x.fst) ↦
    ⟨(isDualDiffAt_dualPowDual hx).mul
      (isDualDiffAt_dualConfluent a (b + 1) (by simpa using hb_add_nat hb 1) x), ?_⟩
  have hd := iteratedDualDeriv_rpow_b_mul_dualConfluent 1 a (b + 1)
    (by simpa [add_sub_cancel_right] using hb) hx
  simp only [iteratedDualDeriv_one, add_sub_cancel_right, pow_one, ascPochhammer_one,
    Polynomial.eval_X, Nat.cast_one] at hd; linear_combination hd
/-- Theorem 7.1, formula 3 (Eq. (7.24), TeX L616). -/
theorem isDualAntiderivOn_rpow_a_mul_dualConfluent (a b : DualNumber ℝ) (ha : (a - 1).fst ≠ 0)
    (hb : ∀ m : ℕ, b.fst ≠ -(m : ℝ)) (C : DualNumber ℝ) :
    IsDualAntiderivOn (fun x ↦ dualPowDual x (a - 2) * dualConfluent a b x)
      (fun x ↦ dualDiv (dualPowDual x (a - 1)) (a - 1) * dualConfluent (a - 1) b x + C)
      {x : DualNumber ℝ | 0 < x.fst} := by
  refine isDualAntiderivOn_dualDiv_mul ha C fun x (hx : 0 < x.fst) ↦
    ⟨(isDualDiffAt_dualPowDual hx).mul (isDualDiffAt_dualConfluent (a - 1) b hb x), ?_⟩
  have hd := iteratedDualDeriv_rpow_a_mul_dualConfluent 1 (a - 1) b hb hx
  simp only [iteratedDualDeriv_one, Nat.cast_one, sub_add_cancel, ascPochhammer_one,
    Polynomial.eval_X, show a - 1 - 1 = a - 2 by ring] at hd; linear_combination hd
/-- Theorem 7.1, formula 4 (Eq. (7.25), TeX L617). -/
theorem isDualAntiderivOn_exp_neg_mul_dualConfluent (a b : DualNumber ℝ)
    (hab : (1 + a - b).fst ≠ 0) (hb : ∀ m : ℕ, (b - 1).fst ≠ -(m : ℝ)) (C : DualNumber ℝ) :
    IsDualAntiderivOn (fun x ↦ dualExp (-x) * dualConfluent a b x)
      (fun x ↦ dualDiv (dualExp (-x) * (b - 1)) (1 + a - b) *
        dualConfluent a (b - 1) x + C) Set.univ := by
  refine isDualAntiderivOn_dualDiv_mul hab C fun x _ ↦ ?_
  obtain ⟨hexp_diff, hexp_deriv⟩ := dual_comp_neg_diff (isDualDiffAt_dualExp (-x))
  have hd_conf := iteratedDualDeriv_dualConfluent 1 a (b - 1) hb x
  simp only [iteratedDualDeriv_one, ascPochhammer_one, Polynomial.eval_X, Nat.cast_one,
    sub_add_cancel] at hd_conf
  refine ⟨(hexp_diff.mul (isDualDiffAt_const (b - 1) x)).mul
    (isDualDiffAt_dualConfluent a (b - 1) hb x), ?_⟩
  rw [dualDeriv_mul (hexp_diff.mul (isDualDiffAt_const (b - 1) x))
      (isDualDiffAt_dualConfluent a (b - 1) hb x),
    dualDeriv_mul hexp_diff (isDualDiffAt_const (b - 1) x), hexp_deriv, dualDeriv_dualExp,
    dualDeriv_const, mul_zero, add_zero, hd_conf, dualDiv_def]
  linear_combination (dualExp (-x) * (a * dualConfluent (a + 1) b x)) *
      mul_inv_of_fst_ne_zero (by simpa using hb 0 : (b - 1).fst ≠ 0) -
    dualExp (-x) * dualConfluent_contig_one a b hb x

end Papers.arxiv_2507_19501
