module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Lederer, Anne Sabourin, Mahsa
   Taheri, "Adaptive tail index estimation: minimal assumptions and non-asymptotic guarantees",
   arXiv:2505.22371 (v2), https://arxiv.org/abs/2505.22371. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_22371.AdaptiveValidation
public import Papers.arxiv_2505_22371.ConcentrationBounds

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf

/-!
# Single-Crossing Dominance and Antitonicity of Centered Gamma Quantiles

Proves stochastic concentration ordering of `|Z_k - 1|` (`Z_k ~ Gamma(k, k)`) as `k` increases via
a single-crossing analysis of the symmetric Erlang absolute-deviation density ratio, establishing
that `gammaAbsDevQuantile k δ` and `hillDevV k δ` are non-increasing in `k ≥ 1` and hence that
`hillDevV` satisfies `IsVarianceProfile`.

## Main declarations

* `Papers.«arxiv-2505.22371».cdf_gammaAbsDevLaw_le_succ`
* `Papers.«arxiv-2505.22371».gammaAbsDevQuantile_antitone_left`
* `Papers.«arxiv-2505.22371».hillDevV_antitone_left`
* `Papers.«arxiv-2505.22371».isVarianceProfile_hillDevV`
* `Papers.«arxiv-2505.22371».minExtremeKInf_hillDevV_le`

## Source correspondence

Corresponds to `arXiv:2505.22371v2` (`Contents2/SectionHill.tex`
and `Proofs.tex`): Condition 1(a) verification in `\label{thm:main}`, `\label{rem:expression_ko}`,
and step `(A.2)` of `\label{sec:proof_prop_lowerBoundKstar}`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology

namespace Papers.arxiv_2505_22371

private lemma mono_Ici {f f' : ℝ → ℝ} {a : ℝ} (hd : ∀ t ∈ Set.Ici a, HasDerivAt f (f' t) t)
    (hnn : ∀ t ∈ Set.Ici a, 0 ≤ f' t) : MonotoneOn f (Set.Ici a) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici a)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ hnn t (interior_subset ht))

private lemma anti_Ici {f f' : ℝ → ℝ} {a : ℝ} (hd : ∀ t ∈ Set.Ici a, HasDerivAt f (f' t) t)
    (hnp : ∀ t ∈ Set.Ici a, f' t ≤ 0) : AntitoneOn f (Set.Ici a) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici a)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ hnp t (interior_subset ht))

private lemma nonneg_Icc_of_single_crossing {Δ Δ' : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn Δ (Set.Icc a b)) (ha : 0 ≤ Δ a) (hb : 0 ≤ Δ b)
    (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt Δ (Δ' x) x)
    (hsc : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b, x < y → Δ' x < 0 → Δ' y ≤ 0) :
    ∀ y ∈ Set.Icc a b, 0 ≤ Δ y := fun y hy ↦ by
  by_contra hlt; push Not at hlt
  have hya : a < y := lt_of_le_of_ne hy.1 fun h ↦ by subst h; linarith
  have hyb : y < b := lt_of_le_of_ne hy.2 fun h ↦ by subst h; linarith
  by_cases hall : ∀ x ∈ Set.Ioo a y, 0 ≤ Δ' x
  · have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a y)
      (hcont.mono (Set.Icc_subset_Icc_right hy.2))
      (fun x hx ↦ by rw [interior_Icc] at hx; exact (hd x ⟨hx.1, hx.2.trans hyb⟩).hasDerivWithinAt)
      (fun x hx ↦ hall x (by rwa [interior_Icc] at hx))
    linarith [hmono ⟨le_rfl, hya.le⟩ ⟨hya.le, le_rfl⟩ hya.le]
  · push Not at hall; obtain ⟨u, hu, hdu⟩ := hall
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc y b)
      (hcont.mono (Set.Icc_subset_Icc_left hy.1))
      (fun x hx ↦ by rw [interior_Icc] at hx; exact (hd x ⟨hya.trans hx.1, hx.2⟩).hasDerivWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        exact hsc u ⟨hu.1, hu.2.trans hyb⟩ x ⟨hya.trans hx.1, hx.2⟩ (hu.2.trans hx.1) hdu)
    linarith [hanti ⟨le_rfl, hyb.le⟩ ⟨hyb.le, le_rfl⟩ hyb.le]

private noncomputable def erlangAbsDevCdf (k : ℕ) (y : ℝ) : ℝ :=
  TauCeti.regularizedGamma (k : ℝ) ((k : ℝ) * (1 + y)) -
    TauCeti.regularizedGamma (k : ℝ) ((k : ℝ) * (1 - y))

private noncomputable def erlangNormConst (k : ℕ) : ℝ :=
  (k : ℝ) ^ k * Real.exp (-(k : ℝ)) / ((k - 1).factorial : ℝ)

private noncomputable def erlangNormRatio (k : ℕ) : ℝ :=
  Real.exp (-1) * (1 + 1 / (k : ℝ)) ^ (k + 1)

private noncomputable def densityLogTilt (k : ℕ) (u : ℝ) : ℝ :=
  ((k : ℝ) - 1) * Real.log ((1 - u) / (1 + u)) + 2 * (k : ℝ) * u

private noncomputable def densityPlus (k : ℕ) (u : ℝ) : ℝ :=
  erlangNormRatio k * (1 + u) * Real.exp (-u)

private noncomputable def densityMinus (k : ℕ) (u : ℝ) : ℝ :=
  erlangNormRatio k * (1 - u) * Real.exp u

private noncomputable def densityRatio (k : ℕ) (u : ℝ) : ℝ :=
  (densityPlus k u + Real.exp (densityLogTilt k u) * densityMinus k u) /
    (1 + Real.exp (densityLogTilt k u))

private lemma hasDerivAt_exp_neg (t : ℝ) :
    HasDerivAt (fun z : ℝ ↦ Real.exp (-z)) (-Real.exp (-t)) t :=
  ((hasDerivAt_id' t).neg.exp).congr_deriv (by simp)

private lemma hasDerivAt_regGamma_scale {k : ℕ} (hk : 1 ≤ k) {c u : ℝ} (hpos : 0 < 1 + c * u) :
    HasDerivAt (fun z : ℝ ↦ TauCeti.regularizedGamma (k : ℝ) ((k : ℝ) * (1 + c * z)))
      (c * erlangNormConst k * (1 + c * u) ^ (k - 1) * Real.exp (-(k : ℝ) * (c * u))) u := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hinner : HasDerivAt (fun z : ℝ ↦ (k : ℝ) * (1 + c * z)) ((k : ℝ) * c) u :=
    ((((hasDerivAt_id' u).const_mul c).const_add 1).const_mul (k : ℝ)).congr_deriv (by ring)
  refine ((TauCeti.hasDerivAt_regularizedGamma hk_pos (mul_pos hk_pos hpos)).comp u
    hinner).congr_deriv ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [erlangNormConst, Nat.add_sub_cancel, show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring,
    show Real.Gamma ((m + 1 : ℕ) : ℝ) = (m.factorial : ℝ) by
      rw [Nat.cast_succ, Real.Gamma_nat_eq_factorial], Real.rpow_natCast, mul_pow,
    show -(((m + 1 : ℕ) : ℝ) * (1 + c * u)) =
      -((m + 1 : ℕ) : ℝ) + -((m + 1 : ℕ) : ℝ) * (c * u) by ring, Real.exp_add, pow_succ]; ring

private lemma erlangNormConst_succ {k : ℕ} (hk : 1 ≤ k) :
    erlangNormConst (k + 1) = erlangNormConst k * erlangNormRatio k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hfac_eq : k.factorial = k * (k - 1).factorial := by
    cases k with | zero => omega | succ m => simp [Nat.factorial_succ]
  have hfac_ne : (((k - 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_pos (k - 1)).ne'
  rw [erlangNormConst, erlangNormConst, erlangNormRatio, Nat.add_sub_cancel, hfac_eq, Nat.cast_mul,
    show -(((k + 1 : ℕ) : ℝ)) = -(k : ℝ) + (-1) by push_cast; ring, Real.exp_add,
    show (1 + 1 / (k : ℝ)) = (((k + 1 : ℕ) : ℝ)) / (k : ℝ) by push_cast; field_simp [hk_pos.ne'],
    div_pow, pow_succ (k : ℝ) k]; field_simp [hk_pos.ne', hfac_ne]

private lemma hasDerivAt_erlangAbsDevCdf_diff_Ioo {k : ℕ} (hk : 1 ≤ k) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun z ↦ erlangAbsDevCdf (k + 1) z - erlangAbsDevCdf k z)
      (erlangNormConst k * (1 + u) ^ (k - 1) * Real.exp (-(k : ℝ) * u) *
        (1 + Real.exp (densityLogTilt k u)) * (densityRatio k u - 1)) u := by
  have hd_single : ∀ j : ℕ, 1 ≤ j →
      HasDerivAt (erlangAbsDevCdf j) (erlangNormConst j * ((1 + u) ^ (j - 1) *
        Real.exp (-(j : ℝ) * u) + (1 - u) ^ (j - 1) * Real.exp ((j : ℝ) * u))) u := fun j hj ↦ by
    have hd1 : HasDerivAt (fun z : ℝ ↦ TauCeti.regularizedGamma (j : ℝ) ((j : ℝ) * (1 + z)))
        (erlangNormConst j * (1 + u) ^ (j - 1) * Real.exp (-(j : ℝ) * u)) u := by
      simpa [one_mul] using hasDerivAt_regGamma_scale hj (c := 1) (u := u) (by linarith [hu.1])
    have hd2 : HasDerivAt (fun z : ℝ ↦ TauCeti.regularizedGamma (j : ℝ) ((j : ℝ) * (1 - z)))
        (-(erlangNormConst j * (1 - u) ^ (j - 1) * Real.exp ((j : ℝ) * u))) u := by
      have h := (hasDerivAt_regGamma_scale hj (c := -1) (u := u) (by linarith [hu.2])).congr_deriv
        (by
          rw [show 1 + (-1 : ℝ) * u = 1 - u by ring, show -(j : ℝ) * (-1 * u) = (j : ℝ) * u by ring]
          : (-1 : ℝ) * erlangNormConst j * (1 + (-1 : ℝ) * u) ^ (j - 1) *
              Real.exp (-(j : ℝ) * ((-1 : ℝ) * u)) =
            (-1 : ℝ) * erlangNormConst j * (1 - u) ^ (j - 1) * Real.exp ((j : ℝ) * u))
      exact (show HasDerivAt (fun z ↦ TauCeti.regularizedGamma (j : ℝ) ((j : ℝ) * (1 - z)))
        ((-1 : ℝ) * erlangNormConst j * (1 - u) ^ (j - 1) * Real.exp ((j : ℝ) * u)) u by
          simpa only [neg_one_mul, ← sub_eq_add_neg] using h).congr_deriv (by ring)
    exact (hd1.sub hd2).congr_deriv (by ring)
  refine ((hd_single (k + 1) (by omega)).sub (hd_single k hk)).congr_deriv ?_
  have hu1 : 0 < 1 + u := by linarith [hu.1]
  have h1m_eq : (1 - u) ^ (k - 1) * Real.exp ((k : ℝ) * u) =
      (1 + u) ^ (k - 1) * Real.exp (-(k : ℝ) * u) * Real.exp (densityLogTilt k u) := by
    have hq : ((1 - u) / (1 + u)) ^ (k - 1) * Real.exp (2 * (k : ℝ) * u) =
        Real.exp (densityLogTilt k u) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (div_pos (by linarith [hu.2]) hu1),
        Nat.cast_sub hk, Nat.cast_one, mul_comm, ← Real.exp_add, densityLogTilt]; congr 1; ring
    rw [← hq, div_pow, show Real.exp ((k : ℝ) * u) =
      Real.exp (-(k : ℝ) * u) * Real.exp (2 * (k : ℝ) * u) by rw [← Real.exp_add]; congr 1; ring]
    field_simp [(pow_pos hu1 (k - 1)).ne']
  rw [erlangNormConst_succ hk, Nat.add_sub_cancel, densityRatio, densityPlus, densityMinus,
    show (1 + u) ^ k = (1 + u) ^ (k - 1) * (1 + u) by rw [← pow_succ, Nat.sub_add_cancel hk],
    show (1 - u) ^ k = (1 - u) ^ (k - 1) * (1 - u) by rw [← pow_succ, Nat.sub_add_cancel hk],
    show Real.exp (-(((k + 1 : ℕ) : ℝ)) * u) = Real.exp (-(k : ℝ) * u) * Real.exp (-u) by
      rw [← Real.exp_add]; congr 1; push_cast; ring,
    show Real.exp (((k + 1 : ℕ) : ℝ) * u) = Real.exp ((k : ℝ) * u) * Real.exp u by
      rw [← Real.exp_add]; congr 1; push_cast; ring,
    show (1 - u) ^ (k - 1) * (1 - u) * (Real.exp ((k : ℝ) * u) * Real.exp u) =
      ((1 - u) ^ (k - 1) * Real.exp ((k : ℝ) * u)) * (1 - u) * Real.exp u by ring, h1m_eq]
  field_simp [(by positivity : 1 + Real.exp (densityLogTilt k u) ≠ 0)]

private lemma log_one_add_le_pade {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x - 3 * x ^ 2 / (6 + 4 * x) := by
  have hle := mono_Ici (f := fun t ↦ t - 3 * t ^ 2 / (6 + 4 * t) - Real.log (1 + t))
    (f' := fun t ↦ 4 * t ^ 3 / ((1 + t) * (6 + 4 * t) ^ 2))
    (fun t (ht : 0 ≤ t) ↦ by
      have h1t : (0 : ℝ) < 1 + t := by linarith
      have h6t : (0 : ℝ) < 6 + 4 * t := by linarith
      refine (((hasDerivAt_id' t).sub (((hasDerivAt_pow 2 t).const_mul 3).div
        (((hasDerivAt_id' t).const_mul 4).const_add 6) h6t.ne')).sub
        (((hasDerivAt_id' t).const_add 1).log h1t.ne')).congr_deriv ?_
      field_simp [h1t.ne', h6t.ne']; ring)
    (fun t (ht : 0 ≤ t) ↦ by positivity) (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
  dsimp only at hle; rw [add_zero, Real.log_one] at hle; norm_num at hle; linarith

private lemma log_one_add_div_one_sub_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * u ≤ Real.log ((1 + u) / (1 - u)) ∧
      Real.log ((1 + u) / (1 - u)) ≤ 2 * u + 2 * u ^ 3 / (3 * (1 - u ^ 2)) := by
  have hd_log : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt (fun z ↦ Real.log ((1 + z) / (1 - z))) (2 / (1 - t ^ 2)) t := fun t ht ↦ by
    have h1pt : 0 < 1 + t := by linarith [ht.1]
    have h1mt : 0 < 1 - t := by linarith [ht.2]
    have h1sq : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hcongr : (fun z : ℝ ↦ Real.log (1 + z) - Real.log (1 - z)) =ᶠ[𝓝 t]
        fun z ↦ Real.log ((1 + z) / (1 - z)) := by
      filter_upwards [Ioo_mem_nhds (by linarith [ht.1] : -1 < t) ht.2] with z hz
      rw [Real.log_div (by linarith [hz.1]) (by linarith [hz.2])]
    refine (((((hasDerivAt_id' t).const_add 1).log h1pt.ne').sub
      (((hasDerivAt_id' t).const_sub 1).log h1mt.ne')).congr_of_eventuallyEq
      hcongr.symm).congr_deriv ?_
    have hprod : (1 + t) * (1 - t) = 1 - t ^ 2 := by ring
    field_simp [h1pt.ne', h1mt.ne', h1sq.ne']; linarith [hprod]
  have mono_Ico' : ∀ {f f' : ℝ → ℝ}, (∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt f (f' t) t) →
      (∀ t ∈ Set.Ico (0 : ℝ) 1, 0 ≤ f' t) → f 0 ≤ f u := fun hd hnn ↦
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ hnn t (interior_subset ht)) ⟨le_rfl, zero_lt_one⟩ ⟨hu0, hu1⟩ hu0
  constructor
  · have hle := mono_Ico' (f := fun t ↦ Real.log ((1 + t) / (1 - t)) - 2 * t)
      (f' := fun t ↦ 2 * t ^ 2 / (1 - t ^ 2))
      (fun t ht ↦ ((hd_log t ht).sub ((hasDerivAt_id' t).const_mul 2)).congr_deriv (by
        have h1sq : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        field_simp [h1sq.ne']; ring))
      (fun t ht ↦ div_nonneg (by positivity) (by nlinarith [ht.1, ht.2]))
    rw [add_zero, sub_zero, div_one, Real.log_one] at hle; linarith
  · have hle := mono_Ico'
      (f := fun t ↦ 2 * t + 2 * t ^ 3 / (3 * (1 - t ^ 2)) - Real.log ((1 + t) / (1 - t)))
      (f' := fun t ↦ 4 * t ^ 4 / (3 * (1 - t ^ 2) ^ 2))
      (fun t ht ↦ by
        have h1sq : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        refine ((((hasDerivAt_id' t).const_mul 2).add (((hasDerivAt_pow 3 t).const_mul 2).div
          (((hasDerivAt_pow 2 t).const_sub 1).const_mul 3) (by positivity))).sub
          (hd_log t ht)).congr_deriv ?_; field_simp [h1sq.ne']; ring)
      (fun _ _ ↦ by positivity)
    rw [add_zero, sub_zero, div_one, Real.log_one] at hle; norm_num at hle; linarith

private lemma log_erlangNormRatio_le {k : ℕ} (hk : 1 ≤ k) :
    Real.log (erlangNormRatio k) ≤ (3 * (k : ℝ) + 1) / ((k : ℝ) * (6 * (k : ℝ) + 4)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [erlangNormRatio, Real.log_mul (Real.exp_pos _).ne' (pow_pos (by positivity) _).ne',
    Real.log_exp, Real.log_pow, Nat.cast_add, Nat.cast_one]
  have hmul := mul_le_mul_of_nonneg_left (log_one_add_le_pade (by positivity : 0 ≤ 1 / (k : ℝ)))
    (by positivity : 0 ≤ (k : ℝ) + 1)
  have halg : -1 + ((k : ℝ) + 1) *
      (1 / (k : ℝ) - 3 * (1 / (k : ℝ)) ^ 2 / (6 + 4 * (1 / (k : ℝ)))) =
      (3 * (k : ℝ) + 1) / ((k : ℝ) * (6 * (k : ℝ) + 4)) := by
    field_simp [hk_pos.ne', (by positivity : (6 * (k : ℝ) + 4) ≠ 0)]; ring
  linarith

private lemma antitoneOn_densityPlus (k : ℕ) : AntitoneOn (densityPlus k) (Set.Ici 0) := by
  have hr : 0 ≤ erlangNormRatio k := by rw [erlangNormRatio]; positivity
  exact anti_Ici (f' := fun t ↦ -(erlangNormRatio k * t * Real.exp (-t)))
    (fun t _ ↦ ((((hasDerivAt_id' t).const_add 1).const_mul (erlangNormRatio k)).mul
      (hasDerivAt_exp_neg t)).congr_deriv (by ring))
    (fun t (ht : 0 ≤ t) ↦ by nlinarith [mul_nonneg (mul_nonneg hr ht) (Real.exp_pos (-t)).le])

private lemma antitoneOn_densityMinus (k : ℕ) : AntitoneOn (densityMinus k) (Set.Ici 0) := by
  have hr : 0 ≤ erlangNormRatio k := by rw [erlangNormRatio]; positivity
  exact anti_Ici (f' := fun t ↦ -(erlangNormRatio k * t * Real.exp t))
    (fun t _ ↦ ((((hasDerivAt_id' t).const_sub 1).const_mul (erlangNormRatio k)).mul
      (hasDerivAt_exp t)).congr_deriv (by ring))
    (fun t (ht : 0 ≤ t) ↦ by nlinarith [mul_nonneg (mul_nonneg hr ht) (Real.exp_pos t).le])

private lemma densityMinus_le_densityPlus (k : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    densityMinus k u ≤ densityPlus k u := by
  have hr : 0 ≤ erlangNormRatio k := by rw [erlangNormRatio]; positivity
  rcases hu1.eq_or_lt with rfl | hlt
  · simp only [densityMinus, sub_self, mul_zero, zero_mul, densityPlus]; positivity
  · have hexp := Real.exp_le_exp.mpr (log_one_add_div_one_sub_bounds hu0 hlt).1
    rw [Real.exp_log (div_pos (by linarith) (by linarith)), le_div_iff₀ (by linarith)] at hexp
    have hmul : (1 - u) * Real.exp u ≤ (1 + u) * Real.exp (-u) :=
      (by rw [mul_comm (Real.exp (2 * u)), mul_assoc, ← Real.exp_add]; congr 2; ring :
        (1 - u) * Real.exp u = (Real.exp (2 * u) * (1 - u)) * Real.exp (-u)).le.trans
        (mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le)
    rw [densityMinus, densityPlus, mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hmul hr

private lemma hasDerivAt_densityLogTilt {k : ℕ} {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    HasDerivAt (densityLogTilt k) (2 * (1 - (k : ℝ) * u ^ 2) / (1 - u ^ 2)) u := by
  have h1pu : 0 < 1 + u := by linarith [hu.1]
  have h1mu : 0 < 1 - u := by linarith [hu.2]
  have h1sq : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hcongr : (fun z : ℝ ↦ Real.log (1 - z) - Real.log (1 + z)) =ᶠ[𝓝 u]
      fun z ↦ Real.log ((1 - z) / (1 + z)) := by
    filter_upwards [Ioo_mem_nhds (by linarith [hu.1] : -1 < u) hu.2] with z hz
    rw [Real.log_div (by linarith [hz.2]) (by linarith [hz.1])]
  refine (((((((hasDerivAt_id' u).const_sub 1).log h1mu.ne').sub
    (((hasDerivAt_id' u).const_add 1).log h1pu.ne')).congr_of_eventuallyEq hcongr.symm).const_mul
    ((k : ℝ) - 1)).add ((hasDerivAt_id' u).const_mul (2 * (k : ℝ)))).congr_deriv ?_
  have hprod : (1 - u) * (1 + u) = 1 - u ^ 2 := by ring
  field_simp [h1pu.ne', h1mu.ne', h1sq.ne']; nlinarith [hprod]

private lemma weighted_avg_le_of_le {A₁ A₂ B₁ B₂ q₁ q₂ : ℝ}
    (hA : A₂ ≤ A₁) (hB : B₂ ≤ B₁) (hBA : B₁ ≤ A₁) (hq0 : 0 ≤ q₁) (hq : q₁ ≤ q₂) :
    (A₂ + q₂ * B₂) / (1 + q₂) ≤ (A₁ + q₁ * B₁) / (1 + q₁) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hBA) (sub_nonneg.mpr hq),
    mul_nonneg (sub_nonneg.mpr hA) (by linarith : 0 ≤ 1 + q₁),
    mul_nonneg (sub_nonneg.mpr hB) (mul_nonneg (hq0.trans hq) (by linarith : 0 ≤ 1 + q₁))]

private lemma antitoneOn_densityRatio {k : ℕ} (hk : 1 ≤ k) :
    AntitoneOn (densityRatio k) (Set.Icc 0 (1 / √(k : ℝ))) := fun u₁ hu₁ u₂ hu₂ hle ↦ by
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hub_le1 : 1 / √(k : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by rw [Real.le_sqrt zero_le_one (by positivity)]; linarith) (by positivity)
  have hq : Real.exp (densityLogTilt k u₁) ≤ Real.exp (densityLogTilt k u₂) := by
    refine Real.exp_le_exp.mpr ?_
    rcases eq_or_ne k 1 with rfl | hne
    · simp only [densityLogTilt, Nat.cast_one, sub_self, zero_mul, zero_add]; linarith
    · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
      have hub_lt1 : 1 / √(k : ℝ) < 1 :=
        (div_lt_one (by positivity)).mpr (by rw [Real.lt_sqrt zero_le_one]; linarith)
      exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / √(k : ℝ)))
        (fun t ht ↦ (hasDerivAt_densityLogTilt ⟨ht.1, ht.2.trans_lt hub_lt1⟩
          ).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hasDerivAt_densityLogTilt ⟨(interior_subset ht).1,
          (interior_subset ht).2.trans_lt hub_lt1⟩).hasDerivWithinAt)
        (fun t ht ↦ by
          have ht' := interior_subset ht
          have hsq : t ^ 2 ≤ 1 / (k : ℝ) := by
            have := pow_le_pow_left₀ ht'.1 ht'.2 2
            rwa [one_div_pow, Real.sq_sqrt (by positivity)] at this
          have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (k : ℝ))
          rw [mul_one_div_cancel (by positivity)] at hmul
          exact div_nonneg (by linarith) (by nlinarith [ht'.1, ht'.2.trans_lt hub_lt1]))
        hu₁ hu₂ hle
  exact weighted_avg_le_of_le (antitoneOn_densityPlus k hu₁.1 hu₂.1 hle)
    (antitoneOn_densityMinus k hu₁.1 hu₂.1 hle)
    (densityMinus_le_densityPlus k hu₁.1 (hu₁.2.trans hub_le1)) (Real.exp_pos _).le hq

private lemma densityPlus_u1_lt_one {k : ℕ} (hk : 2 ≤ k) :
    densityPlus k √(3 / ((k : ℝ) + 2)) < 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set u₁ : ℝ := √(3 / ((k : ℝ) + 2))
  have hu₁_pos : 0 < u₁ := Real.sqrt_pos.mpr (by positivity)
  have hu₁_sq : u₁ ^ 2 = 3 / ((k : ℝ) + 2) := Real.sq_sqrt (by positivity)
  have hr_pos : 0 < erlangNormRatio k := by rw [erlangNormRatio]; positivity
  rw [← Real.exp_log (show 0 < densityPlus k u₁ by rw [densityPlus]; positivity)]
  refine Real.exp_lt_one_iff.mpr ?_
  rw [densityPlus, Real.log_mul (mul_pos hr_pos (by linarith)).ne' (Real.exp_pos _).ne',
    Real.log_mul hr_pos.ne' (by linarith), Real.log_exp]
  have h1 := log_erlangNormRatio_le (k := k) (by omega)
  have h2 := log_one_add_le_pade hu₁_pos.le
  have h2_eq : 3 * u₁ ^ 2 / (6 + 4 * u₁) = 9 / (((k : ℝ) + 2) * (6 + 4 * u₁)) := by
    rw [hu₁_sq]; field_simp [(by positivity : ((k : ℝ) + 2) ≠ 0),
      (by positivity : (6 + 4 * u₁) ≠ 0)]; ring
  suffices hcmp : (3 * (k : ℝ) + 1) / ((k : ℝ) * (6 * (k : ℝ) + 4)) <
      9 / (((k : ℝ) + 2) * (6 + 4 * u₁)) by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  suffices hlin : 4 * (3 * (k : ℝ) + 1) * ((k : ℝ) + 2) * u₁ <
      36 * (k : ℝ) ^ 2 - 6 * (k : ℝ) - 12 by nlinarith
  set m : ℝ := (k : ℝ) - 2
  have hm : 0 ≤ m := by dsimp [m]; linarith
  have hk_eq : (k : ℝ) = m + 2 := by dsimp [m]; ring
  suffices hsq : (4 * (3 * (k : ℝ) + 1) * ((k : ℝ) + 2) * u₁) ^ 2 <
      (36 * (k : ℝ) ^ 2 - 6 * (k : ℝ) - 12) ^ 2 by
    have : 0 < 36 * (k : ℝ) ^ 2 - 6 * (k : ℝ) - 12 := by rw [hk_eq]; nlinarith
    nlinarith [sq_nonneg (36 * (k : ℝ) ^ 2 - 6 * (k : ℝ) - 12 -
      4 * (3 * (k : ℝ) + 1) * ((k : ℝ) + 2) * u₁)]
  rw [mul_pow, hu₁_sq, show (4 * (3 * (k : ℝ) + 1) * ((k : ℝ) + 2)) ^ 2 * (3 / ((k : ℝ) + 2)) =
    48 * (3 * (k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2) by
      field_simp [(by positivity : ((k : ℝ) + 2) ≠ 0)]; ring, hk_eq]
  nlinarith [sq_nonneg m, sq_nonneg (m ^ 2), mul_nonneg hm (sq_nonneg m)]

private lemma densityRatio_lt_one_of_ge_inv_sqrt {k : ℕ} (hk : 2 ≤ k) {u : ℝ}
    (hu_lo : 1 / √(k : ℝ) ≤ u) (hu_hi : u < 1) : densityRatio k u < 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hu_nn : 0 ≤ u := (by positivity : (0 : ℝ) ≤ 1 / √(k : ℝ)).trans hu_lo
  set u₁ : ℝ := √(3 / ((k : ℝ) + 2))
  have hu₁_pos : 0 < u₁ := Real.sqrt_pos.mpr (by positivity)
  have hu₁_sq : u₁ ^ 2 = 3 / ((k : ℝ) + 2) := Real.sq_sqrt (by positivity)
  have hu₁_lt1 : u₁ < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by positivity) ((div_lt_one (by positivity)).mpr (by linarith))
  have hinv_le_u₁ : 1 / √(k : ℝ) ≤ u₁ := by
    rw [one_div, ← Real.sqrt_inv]
    refine Real.sqrt_le_sqrt ?_
    rw [inv_eq_one_div, div_le_div_iff₀ hk_pos (by positivity)]; linarith
  rcases le_or_gt u u₁ with hu_le | hu_gt
  · have hg_u₁ : 0 ≤ densityLogTilt k u₁ := by
      have hlog_sym := (log_one_add_div_one_sub_bounds hu₁_pos.le hu₁_lt1).2
      rw [densityLogTilt, show Real.log ((1 - u₁) / (1 + u₁)) = -Real.log ((1 + u₁) / (1 - u₁)) by
        rw [← Real.log_inv, inv_div]]
      have hmul := mul_le_mul_of_nonneg_left hlog_sym (by linarith : 0 ≤ (k : ℝ) - 1)
      have h1sq : 0 < 1 - u₁ ^ 2 := by nlinarith [hu₁_pos, hu₁_lt1]
      have halg : 2 * (k : ℝ) * u₁ - ((k : ℝ) - 1) *
          (2 * u₁ + 2 * u₁ ^ 3 / (3 * (1 - u₁ ^ 2))) = 0 := by
        field_simp [h1sq.ne']
        have : ((k : ℝ) + 2) * u₁ ^ 2 = 3 := by
          rw [hu₁_sq]; field_simp [(by positivity : ((k : ℝ) + 2) ≠ 0)]
        nlinarith
      linarith
    have hanti_g : AntitoneOn (densityLogTilt k) (Set.Ico (1 / √(k : ℝ)) 1) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico _ 1)
        (fun t ht ↦ (hasDerivAt_densityLogTilt ⟨(by positivity : (0 : ℝ) ≤ 1 / √(k : ℝ)).trans
          ht.1, ht.2⟩).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hasDerivAt_densityLogTilt ⟨(by positivity : (0 : ℝ) ≤ 1 / √(k : ℝ)).trans
          (interior_subset ht).1, (interior_subset ht).2⟩).hasDerivWithinAt)
        (fun t ht ↦ by
          have ht' := interior_subset ht
          have hsq : 1 / (k : ℝ) ≤ t ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) ht'.1 2
            rwa [one_div_pow, Real.sq_sqrt hk_pos.le] at this
          have hmul := mul_le_mul_of_nonneg_left hsq hk_pos.le
          rw [mul_one_div_cancel hk_pos.ne'] at hmul
          exact div_nonpos_of_nonpos_of_nonneg (by linarith)
            (by nlinarith [(by positivity : (0 : ℝ) ≤ 1 / √(k : ℝ)).trans ht'.1, ht'.2]))
    have hq_ge1 : 1 ≤ Real.exp (densityLogTilt k u) :=
      Real.one_le_exp (hg_u₁.trans (hanti_g ⟨hu_lo, hu_hi⟩ ⟨hinv_le_u₁, hu₁_lt1⟩ hu_le))
    let symK : ℝ → ℝ := fun t ↦ ((1 + t) * Real.exp (-t) + (1 - t) * Real.exp t) / 2
    have hsym_hd : ∀ t : ℝ, HasDerivAt symK (-(t * (Real.exp t + Real.exp (-t)) / 2)) t :=
      fun t ↦ (((((hasDerivAt_id' t).const_add 1).mul (hasDerivAt_exp_neg t)).add
        (((hasDerivAt_id' t).const_sub 1).mul (hasDerivAt_exp t))).div_const 2).congr_deriv
        (by ring)
    have havg_le : densityRatio k u ≤ erlangNormRatio k * symK u :=
      (weighted_avg_le_of_le le_rfl le_rfl (densityMinus_le_densityPlus k hu_nn hu_hi.le)
        zero_le_one hq_ge1).trans_eq (by dsimp [densityPlus, densityMinus, symK]; ring)
    have hA_anti : AntitoneOn symK (Set.Ici 0) := anti_Ici (fun t _ ↦ hsym_hd t)
      (fun t (ht : 0 ≤ t) ↦ by
        have hpos : 0 ≤ Real.exp t + Real.exp (-t) := by positivity
        nlinarith [mul_nonneg ht hpos])
    have hr_pos : 0 < erlangNormRatio k := by rw [erlangNormRatio]; positivity
    have hr_lt : erlangNormRatio k < Real.exp (1 / (2 * (k : ℝ))) := by
      rw [← Real.exp_log hr_pos]
      refine Real.exp_lt_exp.mpr ((log_erlangNormRatio_le (k := k) (by omega)).trans_lt ?_)
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hsym_ub : symK (1 / √(k : ℝ)) ≤ Real.exp (-(1 / (2 * (k : ℝ)))) := by
      let v : ℝ := 1 / √(k : ℝ)
      have hv_nn : 0 ≤ v := by dsimp [v]; positivity
      have hle : symK v * Real.exp (v ^ 2 / 2) ≤ 1 := by
        simpa [symK] using anti_Ici (f := fun t ↦ symK t * Real.exp (t ^ 2 / 2))
          (f' := fun t ↦ -(t ^ 2 * (Real.exp t - Real.exp (-t)) / 2) * Real.exp (t ^ 2 / 2))
          (fun t _ ↦ ((hsym_hd t).mul ((((hasDerivAt_pow 2 t).div_const 2).exp).congr_deriv
            (by ring) : HasDerivAt (fun z : ℝ ↦ Real.exp (z ^ 2 / 2)) (Real.exp (t ^ 2 / 2) * t)
            t)).congr_deriv (by dsimp [symK]; ring))
          (fun t (ht : 0 ≤ t) ↦ by
            have hnn : 0 ≤ (t ^ 2 * (Real.exp t - Real.exp (-t)) / 2) * Real.exp (t ^ 2 / 2) :=
              mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg t)
                (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))) (by norm_num))
                (Real.exp_pos _).le
            linarith) (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hv_nn hv_nn
      have hv2 : v ^ 2 / 2 = 1 / (2 * (k : ℝ)) := by
        dsimp [v]; rw [one_div_pow, Real.sq_sqrt hk_pos.le]; ring
      calc symK v = (symK v * Real.exp (v ^ 2 / 2)) * Real.exp (-(v ^ 2 / 2)) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ 1 * Real.exp (-(v ^ 2 / 2)) := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
        _ = Real.exp (-(1 / (2 * (k : ℝ)))) := by rw [one_mul, hv2]
    calc densityRatio k u ≤ erlangNormRatio k * symK u := havg_le
      _ ≤ erlangNormRatio k * symK (1 / √(k : ℝ)) :=
        mul_le_mul_of_nonneg_left (hA_anti (show (0 : ℝ) ≤ 1 / √(k : ℝ) by positivity) hu_nn hu_lo)
          hr_pos.le
      _ ≤ erlangNormRatio k * Real.exp (-(1 / (2 * (k : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsym_ub hr_pos.le
      _ < Real.exp (1 / (2 * (k : ℝ))) * Real.exp (-(1 / (2 * (k : ℝ)))) :=
        mul_lt_mul_of_pos_right hr_lt (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  · have hle_Rp : densityRatio k u ≤ densityPlus k u := by
      rw [densityRatio, div_le_iff₀ (add_pos zero_lt_one (Real.exp_pos _))]
      nlinarith [densityMinus_le_densityPlus k hu_nn hu_hi.le, Real.exp_pos (densityLogTilt k u)]
    exact hle_Rp.trans_lt
      ((antitoneOn_densityPlus k hu₁_pos.le hu_nn hu_gt.le).trans_lt (densityPlus_u1_lt_one hk))

/-- Pointwise cumulative distribution dominance: for all `k ≥ 1` and `y : ℝ`,
`cdf (gammaAbsDevLaw k) y ≤ cdf (gammaAbsDevLaw (k + 1)) y`. -/
theorem cdf_gammaAbsDevLaw_le_succ {k : ℕ} (hk : 1 ≤ k) (y : ℝ) :
    cdf (gammaAbsDevLaw k) y ≤ cdf (gammaAbsDevLaw (k + 1)) y := by
  rcases le_or_gt y 0 with hy0 | hy_pos
  · rw [cdf_gammaAbsDevLaw_of_nonpos hk hy0, cdf_gammaAbsDevLaw_of_nonpos (by omega) hy0]
  have hcdf_eq : ∀ j : ℕ, 1 ≤ j → cdf (gammaAbsDevLaw j) y = erlangAbsDevCdf j y := fun j hj ↦ by
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
    let _ : IsProbabilityMeasure (gammaMeasure (j : ℝ) (j : ℝ)) :=
      isProbabilityMeasure_gammaMeasure hj_pos hj_pos
    have hset : {z : ℝ | |z - 1| ≤ y} = Set.Icc (1 - y) (1 + y) := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
      constructor <;> intro h <;> constructor <;> linarith
    rw [cdf_gammaAbsDevLaw_eq_measureReal hj, hset,
      ← measureReal_congr (Ioc_ae_eq_Icc (a := 1 - y) (b := 1 + y)),
      TauCeti.Probability.measureReal_Ioc_gammaMeasure hj_pos hj_pos (by linarith)]; rfl
  rw [hcdf_eq k hk, hcdf_eq (k + 1) (by omega)]
  let Δ : ℝ → ℝ := fun z ↦ erlangAbsDevCdf (k + 1) z - erlangAbsDevCdf k z
  have hcontΔ : Continuous Δ := by unfold Δ erlangAbsDevCdf; fun_prop
  have hΔ0 : Δ 0 = 0 := by simp [Δ, erlangAbsDevCdf]
  let W : ℝ → ℝ := fun u ↦ erlangNormConst k * (1 + u) ^ (k - 1) * Real.exp (-(k : ℝ) * u) *
    (1 + Real.exp (densityLogTilt k u))
  have hW_pos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < W u := fun u hu ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hfac : (0 : ℝ) < ((k - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k - 1)
    have hc : 0 < erlangNormConst k := by rw [erlangNormConst]; positivity
    have hu1 : 0 < 1 + u := by linarith [hu.1]
    dsimp [W]; positivity
  have hsc_ub : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / √(k : ℝ)), ∀ v ∈ Set.Ioo (0 : ℝ) (1 / √(k : ℝ)),
      u < v → W u * (densityRatio k u - 1) < 0 → W v * (densityRatio k v - 1) ≤ 0 :=
    fun u hu v hv huv hneg ↦ by
      have hub_le1 : 1 / √(k : ℝ) ≤ 1 := div_le_one_of_le₀
        (by rw [Real.le_sqrt zero_le_one (by positivity)]; exact_mod_cast hk) (by positivity)
      have hRu : densityRatio k u < 1 := by
        have hWu := hW_pos u ⟨hu.1, hu.2.trans_le hub_le1⟩; nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos (hW_pos v ⟨hv.1, hv.2.trans_le hub_le1⟩).le
        (sub_nonpos.mpr
          ((antitoneOn_densityRatio hk ⟨hu.1.le, hu.2.le⟩ ⟨hv.1.le, hv.2.le⟩ huv.le).trans hRu.le))
  suffices hΔy : 0 ≤ Δ y by dsimp [Δ] at hΔy; linarith
  rcases eq_or_ne k 1 with rfl | hne1
  · have hge1 : ∀ z : ℝ, 1 ≤ z → 0 ≤ Δ z := fun z hz ↦ by
      dsimp [Δ, erlangAbsDevCdf]
      rw [Nat.cast_one, one_mul,
        TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ (by linarith : (2 : ℝ) * (1 - z) ≤ 0),
        TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ (by linarith : 1 * (1 - z) ≤ 0),
        sub_zero, sub_zero, TauCeti.regularizedGamma_one (by linarith),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        TauCeti.regularizedGamma_natCast (n := 2) (by norm_num) (by push_cast; linarith)]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one,
        Nat.cast_ofNat]
      set t : ℝ := 1 + z
      have htay := Real.sum_le_exp_of_nonneg (by dsimp [t]; linarith : 0 ≤ t) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
        Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial] at htay
      have hrew : (1 - Real.exp (-(2 * t)) * (1 + 2 * t)) - (1 - Real.exp (-t)) =
          Real.exp (-(2 * t)) * (Real.exp t - (1 + 2 * t)) := by
        have : Real.exp (-(2 * t)) * Real.exp t = Real.exp (-t) := by
          rw [← Real.exp_add]; congr 1; ring
        linarith
      rw [hrew]
      exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (by dsimp [t] at *; nlinarith))
    rcases le_or_gt 1 y with hy1 | hy1
    · exact hge1 y hy1
    · have h1_inv : (1 : ℝ) / √((1 : ℕ) : ℝ) = 1 := by simp
      exact nonneg_Icc_of_single_crossing hcontΔ.continuousOn (by rw [hΔ0]) (hge1 1 le_rfl)
        (fun x hx ↦ hasDerivAt_erlangAbsDevCdf_diff_Ioo le_rfl hx)
        (by simpa only [h1_inv] using hsc_ub) y ⟨hy_pos.le, hy1.le⟩
  · have hk2 : 2 ≤ k := by omega
    have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk2
    have hub_lt1 : 1 / √(k : ℝ) < 1 :=
      (div_lt_one (by positivity)).mpr (by rw [Real.lt_sqrt zero_le_one]; linarith)
    have htend : ∀ j : ℕ, 1 ≤ j → Tendsto (erlangAbsDevCdf j) atTop (𝓝 1) := fun j hj ↦ by
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
      have h1 : Tendsto (fun z : ℝ ↦ TauCeti.regularizedGamma (j : ℝ) ((j : ℝ) * (1 + z)))
          atTop (𝓝 1) := (TauCeti.tendsto_regularizedGamma_atTop hj_pos).comp
        (Tendsto.const_mul_atTop hj_pos (tendsto_const_nhds.add_atTop tendsto_id))
      have h2 : (fun z : ℝ ↦ TauCeti.regularizedGamma (j : ℝ) ((j : ℝ) * (1 - z))) =ᶠ[atTop]
          fun _ ↦ 0 := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
        exact TauCeti.regularizedGamma_eq_zero_of_nonpos_right _
          (mul_nonpos_of_nonneg_of_nonpos hj_pos.le (by linarith))
      change Tendsto (fun z : ℝ ↦ TauCeti.regularizedGamma (j : ℝ) ((j : ℝ) * (1 + z)) -
        TauCeti.regularizedGamma (j : ℝ) ((j : ℝ) * (1 - z))) atTop (𝓝 1)
      simpa only [sub_zero] using h1.sub (tendsto_const_nhds.congr' h2.symm)
    have htendΔ : Tendsto Δ atTop (𝓝 0) := by
      simpa only [sub_self] using (htend (k + 1) (by omega)).sub (htend k hk)
    have hanti1 : AntitoneOn Δ (Set.Icc (1 / √(k : ℝ)) 1) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ 1) hcontΔ.continuousOn
        (fun u hu ↦ by
          rw [interior_Icc] at hu
          exact (hasDerivAt_erlangAbsDevCdf_diff_Ioo hk
            ⟨(by positivity : (0 : ℝ) < 1 / √(k : ℝ)).trans hu.1, hu.2⟩).hasDerivWithinAt)
        (fun u hu ↦ by
          rw [interior_Icc] at hu
          exact mul_nonpos_of_nonneg_of_nonpos
            (hW_pos u ⟨(by positivity : (0 : ℝ) < 1 / √(k : ℝ)).trans hu.1, hu.2⟩).le
            (sub_nonpos.mpr (densityRatio_lt_one_of_ge_inv_sqrt hk2 hu.1.le hu.2).le))
    have hanti2 : AntitoneOn Δ (Set.Ici 1) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 1) hcontΔ.continuousOn
        (fun u hu ↦ by
          have hu1 : (1 : ℝ) < u := by rwa [interior_Ici] at hu
          have hd_hi : ∀ j : ℕ, 1 ≤ j → HasDerivAt (erlangAbsDevCdf j)
              (erlangNormConst j * (1 + u) ^ (j - 1) * Real.exp (-(j : ℝ) * u)) u :=
            fun j hj ↦ by
              have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
              have hd1 : HasDerivAt (fun z ↦ TauCeti.regularizedGamma (j : ℝ) ((j : ℝ) * (1 + z)))
                  (erlangNormConst j * (1 + u) ^ (j - 1) * Real.exp (-(j : ℝ) * u)) u := by
                simpa [one_mul] using hasDerivAt_regGamma_scale hj (c := 1) (u := u) (by linarith)
              have hd2 : HasDerivAt (fun z ↦ TauCeti.regularizedGamma (j : ℝ) ((j : ℝ) * (1 - z)))
                  0 u := (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq (by
                filter_upwards [Ioi_mem_nhds hu1] with z (hz : 1 < z)
                exact TauCeti.regularizedGamma_eq_zero_of_nonpos_right _
                  (mul_nonpos_of_nonneg_of_nonpos hj_pos.le (by linarith)))
              exact (hd1.sub hd2).congr_deriv (sub_zero _)
          have heq : erlangNormConst (k + 1) * (1 + u) ^ (k + 1 - 1) *
                Real.exp (-(((k + 1 : ℕ) : ℝ)) * u) -
              erlangNormConst k * (1 + u) ^ (k - 1) * Real.exp (-(k : ℝ) * u) =
              erlangNormConst k * (1 + u) ^ (k - 1) * Real.exp (-(k : ℝ) * u) *
                (densityPlus k u - 1) := by
            rw [erlangNormConst_succ hk, Nat.add_sub_cancel,
              show (1 + u) ^ k = (1 + u) ^ (k - 1) * (1 + u) by
                rw [← pow_succ, Nat.sub_add_cancel hk],
              show Real.exp (-(((k + 1 : ℕ) : ℝ)) * u) =
                Real.exp (-(k : ℝ) * u) * Real.exp (-u) by
                rw [← Real.exp_add]; congr 1; push_cast; ring, densityPlus]; ring
          exact (((hd_hi (k + 1) (by omega)).sub (hd_hi k hk)).congr_deriv heq).hasDerivWithinAt)
        (fun u hu ↦ by
          have hu1 : (1 : ℝ) < u := by rwa [interior_Ici] at hu
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
          have hfac : (0 : ℝ) < ((k - 1).factorial : ℝ) :=
            by exact_mod_cast Nat.factorial_pos (k - 1)
          have hc_pos : 0 < erlangNormConst k := by rw [erlangNormConst]; positivity
          have hu1_pos : 0 < 1 + u := by linarith
          have hu₁_lt1 : √(3 / ((k : ℝ) + 2)) < 1 := by
            rw [← Real.sqrt_one]
            exact Real.sqrt_lt_sqrt (by positivity) ((div_lt_one (by positivity)).mpr (by linarith))
          have hp_lt1 : densityPlus k u < 1 :=
            (antitoneOn_densityPlus k (Real.sqrt_nonneg _) (by linarith : (0 : ℝ) ≤ u)
              (hu₁_lt1.le.trans hu1.le)).trans_lt (densityPlus_u1_lt_one hk2)
          exact mul_nonpos_of_nonneg_of_nonpos
            (show 0 ≤ erlangNormConst k * (1 + u) ^ (k - 1) * Real.exp (-(k : ℝ) * u) by positivity)
            (sub_nonpos.mpr hp_lt1.le))
    have hanti_tail : AntitoneOn Δ (Set.Ici (1 / √(k : ℝ))) := fun x hx y' hy' hxy ↦ by
      rcases le_total y' 1 with hy1 | h1y
      · exact hanti1 ⟨hx, hxy.trans hy1⟩ ⟨hy', hy1⟩ hxy
      rcases le_total 1 x with h1x | hx1
      · exact hanti2 h1x h1y hxy
      · exact (hanti2 (le_rfl : (1 : ℝ) ∈ Set.Ici 1) h1y h1y).trans
          (hanti1 ⟨hx, hx1⟩ ⟨hub_lt1.le, le_rfl⟩ hx1)
    have htail_nn : ∀ z : ℝ, 1 / √(k : ℝ) ≤ z → 0 ≤ Δ z := fun z hz ↦
      le_of_tendsto htendΔ (eventually_atTop.mpr ⟨z, fun w hw ↦ hanti_tail hz (hz.trans hw) hw⟩)
    rcases le_or_gt (1 / √(k : ℝ)) y with hy_ge | hy_lt
    · exact htail_nn y hy_ge
    · exact nonneg_Icc_of_single_crossing hcontΔ.continuousOn (by rw [hΔ0])
        (htail_nn _ le_rfl)
        (fun x hx ↦ hasDerivAt_erlangAbsDevCdf_diff_Ioo hk ⟨hx.1, hx.2.trans hub_lt1⟩)
        hsc_ub y ⟨hy_pos.le, hy_lt.le⟩

/-- Antitonicity of `gammaAbsDevQuantile k δ` in `k ≥ 1` for every `δ ∈ (0, 1)`. -/
theorem gammaAbsDevQuantile_antitone_left {k₁ k₂ : ℕ} {δ : ℝ} (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    gammaAbsDevQuantile k₂ δ ≤ gammaAbsDevQuantile k₁ δ := by
  have hstep : ∀ m : ℕ, 1 ≤ m → gammaAbsDevQuantile (m + 1) δ ≤ gammaAbsDevQuantile m δ :=
    fun m hm ↦ by
      rw [gammaAbsDevQuantile_def, gammaAbsDevQuantile_def]
      exact (Measure.cdf_le_iff_quantile_le (gammaAbsDevLaw (m + 1)) (gammaAbsDevLaw m)).mp
        (cdf_gammaAbsDevLaw_le_succ hm) (1 - δ) (by linarith [hδ.2]) (by linarith [hδ.1])
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simp
  | succ d ih => exact (hstep (k₁ + d) (by omega)).trans (ih (by omega))

/-- Antitonicity of `hillDevV k δ` in `k ≥ 1` for every `δ ∈ (0, 1)`. -/
theorem hillDevV_antitone_left {k₁ k₂ : ℕ} {δ : ℝ} (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    hillDevV k₂ δ ≤ hillDevV k₁ δ := by
  rw [hillDevV_def, hillDevV_def]
  exact gammaAbsDevQuantile_antitone_left hk₁ hk ⟨half_pos hδ.1, by linarith [hδ.2]⟩

/-- The exact Gamma absolute-deviation `(1 - δ / 2)`-quantile `hillDevV` satisfies
`IsVarianceProfile` (non-negative, antitone in `k ≥ 1`, and tending to `0` as `k → ∞`). -/
theorem isVarianceProfile_hillDevV : IsVarianceProfile hillDevV :=
  isVarianceProfile_iff.mpr fun δ hδ ↦ ⟨fun _ hk ↦ hillDevV_nonneg hk δ,
    fun _ _ hk₁ hle ↦ hillDevV_antitone_left hk₁ hle hδ, tendsto_hillDevV_atTop_zero hδ⟩

/-- Explicit logarithmic upper bound on `minExtremeKInf hillDevV δ grid`: for `δ ∈ (0, 1)` and
nonempty `grid`, `minExtremeKInf hillDevV δ grid ≤ 4 * (1 + √2) ^ 2 * log (4 * |grid| / δ) ≤
36 * log (4 * |grid| / δ)`. -/
theorem minExtremeKInf_hillDevV_le {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {grid : Finset ℕ} (hne : grid.Nonempty) :
    ((minExtremeKInf hillDevV δ grid : ℕ) : ℝ) ≤
        4 * (1 + √2) ^ 2 * Real.log (4 * (grid.card : ℝ) / δ) ∧
      4 * (1 + √2) ^ 2 * Real.log (4 * (grid.card : ℝ) / δ) ≤
        36 * Real.log (4 * (grid.card : ℝ) / δ) := by
  obtain ⟨k, hk1, hk_le, hV⟩ := exists_hillDevV_lt_one_half hδ (Finset.one_le_card.mpr hne)
  have hmin : minExtremeKInf hillDevV δ grid ≤ k :=
    minExtremeKInf_le_of_lt_half hk1 (by rwa [gridTol_eq])
  exact ⟨(Nat.cast_le.mpr hmin).trans hk_le,
    (sInf_hillDevV_lt_one_half_le hδ (Finset.one_le_card.mpr hne)).2.2⟩

end Papers.arxiv_2505_22371
