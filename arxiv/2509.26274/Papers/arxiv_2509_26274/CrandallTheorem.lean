module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas A. Buchheit, Jonathan K. Busse,
   Torsten Keßler, Filipp N. Rybakov, "Zeta expansion for long-range interactions under
   periodic boundary conditions with applications to micromagnetics", arXiv:2509.26274,
   https://arxiv.org/abs/2509.26274, DOI: https://doi.org/10.1016/j.jcp.2026.114885. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26274.SetZetaCrandall

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Theorem 2.6: Crandall Representation and Multi-Index Derivatives

Formalization under standard Lean axioms of Theorem 2.6 (`thm:crandall`, `main.tex` lines 401–474)
for arbitrary derivative multi-indices $\bm\alpha \in \mathbb{N}^d$ from Andreas A. Buchheit,
Jonathan K. Busse, Torsten Keßler, and Filipp N. Rybakov, *Zeta expansion for long-range
interactions under periodic boundary conditions with applications to micromagnetics*
(`arXiv:2509.26274v3`).

## Main declarations

- `Papers.«arxiv-2509.26274».crandallZeta_ofRealPi_eq_setZeta`: base $\bm\alpha = \bm 0$
  agreement $Z_{L_{\mathrm{far}}, \nu}(\bm r) = \mathrm{crandallZeta}(\bm r)$ for
  $\mathrm{Re}(\nu) > n$ and $\bm r \notin L_{\mathrm{far}}$.
- `Papers.«arxiv-2509.26274».partialDerivVec_crandallZeta_eq`: holomorphic multi-index derivative
  representation on $D_{L_{\mathrm{far}}} \subseteq \mathbb{C}^d$ with the chain-rule sign
  $(-1)^{|\bm\alpha|}\lambda^{-|\bm\alpha|}$ on $G_\nu^{(\bm\alpha)}$ and
  $g_\nu^{(\bm\alpha)}$.
- `Papers.«arxiv-2509.26274».partialDerivVec_setZeta_eq_crandall`: full repaired Theorem 2.6
  identifying $\partial^{\bm\alpha} Z_{L_{\mathrm{far}}, \nu}(\bm r)$ with the Crandall
  series for all $\bm\alpha \in \mathbb{N}^d$, $\mathrm{Re}(\nu) > n$, $\lambda > 0$, and
  $\bm r \notin L_{\mathrm{far}}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2509.26274v3`), Theorem 2.6
(`thm:crandall`, lines 401–474). Formal counterexamples for Erratum 3
(`upperCrandall_zero_ne_neg_half_nu`, `crandallUnsignedDerivRHS`, and
`crandall_unsigned_deriv_counterexample`) are proved in
`Papers.«arxiv-2509.26274».IncompleteBesselEval`.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory Metric Set Topology
open scoped ContDiff Matrix Pointwise Real

namespace Papers.arxiv_2509_26274

/-! ### 4. Agreement with Dirichlet Series and Multi-Index Crandall Derivatives (Theorem 2.6) -/

private lemma re_ofReal_mul_I (x : ℝ) : ((x : ℂ) * Complex.I).re = 0 := by simp

private lemma norm_lowerCrandall_ofRealPi_le_real {ν : ℂ} (hν : 0 < ν.re) {d : ℕ}
    (x : Fin d → ℝ) :
    ‖Complex.lowerCrandall ν (ofRealPi x)‖ ≤ Real.lowerCrandall ν.re (WithLp.toLp 2 x) := by
  rw [Complex.lowerCrandall_eq_integral hν, Real.lowerCrandall_eq_integral hν, norm_mul,
    Complex.norm_ofNat]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  have hnorm_pt : ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖(t : ℂ) ^ (ν - 1) * Complex.exp (-Real.pi * Complex.euclidSq (ofRealPi x) * (t : ℂ) ^ 2)‖ =
        t ^ (ν.re - 1) * Real.exp (-Real.pi * ‖WithLp.toLp 2 x‖ ^ 2 * t ^ 2) := by
    intro t ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1, Complex.sub_re, Complex.one_re,
      Complex.norm_exp]
    congr 2
    have hsq : Complex.euclidSq (ofRealPi x) = ((‖WithLp.toLp 2 x‖ ^ 2 : ℝ) : ℂ) :=
      Complex.euclidSq_ofReal (WithLp.toLp 2 x)
    have hcast : -Real.pi * Complex.euclidSq (ofRealPi x) * (t : ℂ) ^ 2 =
        ((-Real.pi * ‖WithLp.toLp 2 x‖ ^ 2 * t ^ 2 : ℝ) : ℂ) := by
      rw [hsq]; push_cast; ring
    rw [hcast, Complex.ofReal_re]
  have hint : IntegrableOn
      (fun t : ℝ ↦ t ^ (ν.re - 1) * Real.exp (-Real.pi * ‖WithLp.toLp 2 x‖ ^ 2 * t ^ 2))
      (Ioo 0 1) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (ν.re - 1)) (Ioo 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    refine hdom.mono' (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo) ?_
    · exact (ContinuousOn.rpow_const continuousOn_id
        fun t ht ↦ Or.inl (Set.mem_Ioo.mp ht).1.ne').mul
        (Real.continuous_exp.comp_continuousOn (by fun_prop))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _)
        (Real.exp_nonneg _))]
      have hexp : Real.exp (-Real.pi * ‖WithLp.toLp 2 x‖ ^ 2 * t ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _))
          (sq_nonneg t))
      nlinarith [Real.rpow_nonneg ht.1.le (ν.re - 1)]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono_ae
      (hint.congr_fun_ae (Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioo)
        fun t ht ↦ (hnorm_pt t ht).symm))
      hint
      (Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioo) fun t ht ↦
        (hnorm_pt t ht).le))

private def setEqEquiv {α : Type*} {s t : Set α} (h : s = t) : ↑s ≃ ↑t where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun x := ⟨x.1, h.symm ▸ x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma summable_lowerCrandall_bravais {d n : ℕ} (hn_pos : 0 < n) (hn : n ≤ d)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) {lam : ℝ} (hlam : 0 < lam)
    {ν : ℂ} (hν : (n : ℝ) < ν.re) (r : Fin d → ℝ) :
    Summable (fun m : Fin n → ℤ ↦
      Real.lowerCrandall ν.re ((1 / lam) • WithLp.toLp 2 (bravaisVec (d := d) A m - r))) := by
  have hν_pos : 0 < ν.re := (Nat.cast_pos.mpr hn_pos).trans hν
  have hdir := (summable_setZeta_bravais_far hn_pos hn hA (le_refl (bravaisLattice (d := d) A))
    hν r).norm
  let e_primal : (Fin n → ℤ) ≃ ↑(bravaisLattice (d := d) A) :=
    (Equiv.ofInjective _ (bravaisVec_injective hn hA)).trans
      (setEqEquiv (bravaisLattice_def (d := d) A).symm)
  have hbij := e_primal.summable_iff.mpr hdir
  let C : ℝ := Real.Gamma (ν.re / 2) / (Real.pi / lam ^ 2) ^ (ν.re / 2)
  have hC_pos : 0 < C := div_pos (Real.Gamma_pos_of_pos (by positivity))
    (Real.rpow_pos_of_pos (by positivity) _)
  refine summable_of_finite_diff
    (f := fun m : Fin n → ℤ ↦
      if bravaisVec (d := d) A m = r then
        Real.lowerCrandall ν.re ((1 / lam) • WithLp.toLp 2 (bravaisVec (d := d) A m - r))
      else 0) ?_ ?_
  · have hsub_fin : ({m : Fin n → ℤ | bravaisVec (d := d) A m = r}).Finite :=
      Set.Subsingleton.finite fun m₁ hm₁ m₂ hm₂ ↦
        bravaisVec_injective hn hA (hm₁.trans hm₂.symm)
    refine hsub_fin.subset fun m hm ↦ ?_
    simp only [Function.mem_support, ne_eq, Set.mem_ofPred] at hm ⊢
    by_contra hnot; exact hm (ite_eq_right hnot)
  · refine (hbij.mul_left C).of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_)
    · by_cases hm : bravaisVec (d := d) A m = r
      · simp [hm]
      · rw [ite_eq_right hm, sub_zero, Real.lowerCrandall_eq_integral hν_pos]
        exact mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioo fun t ht ↦
          mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_nonneg _))
    · have he_coe : (e_primal m : Fin d → ℝ) = bravaisVec (d := d) A m := rfl
      by_cases hm : bravaisVec (d := d) A m = r
      · simp [he_coe, hm]
      · rw [ite_eq_right hm, sub_zero]
        have hx_ne : WithLp.toLp 2 (bravaisVec (d := d) A m - r) ≠ 0 :=
          fun h0 ↦ sub_ne_zero.mpr hm (congrArg WithLp.ofLp h0)
        have hup_nn : 0 ≤ Real.upperCrandall ν.re
            ((1 / lam) • WithLp.toLp 2 (bravaisVec (d := d) A m - r)) := by
          have hne' : ((1 / lam) • WithLp.toLp 2 (bravaisVec (d := d) A m - r)) ≠ 0 :=
            smul_ne_zero (one_div_ne_zero hlam.ne') hx_ne
          rw [Real.upperCrandall_of_ne_zero ν.re hne']
          exact mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioo fun t ht ↦
            mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_nonneg _))
        have hsum_ul := Real.upperCrandall_add_lowerCrandall hν_pos hlam hx_ne
        have hx_pos : 0 < ‖WithLp.toLp 2 (bravaisVec (d := d) A m - r)‖ :=
          norm_pos_iff.mpr hx_ne
        have hrpow_sq : (‖WithLp.toLp 2 (bravaisVec (d := d) A m - r)‖ ^ 2) ^ (-ν.re / 2) =
            ‖WithLp.toLp 2 (bravaisVec (d := d) A m - r)‖ ^ (-ν.re) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx_pos.le]
          congr 1; push_cast; ring
        simp only [Function.comp_apply, he_coe, ite_eq_right hm]
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, Complex.neg_re]
        dsimp only [C]
        linarith [show (‖WithLp.toLp 2 (bravaisVec (d := d) A m - r)‖ ^ 2) ^ (-ν.re / 2) *
            Real.Gamma (ν.re / 2) / (Real.pi / lam ^ 2) ^ (ν.re / 2) =
          Real.Gamma (ν.re / 2) / (Real.pi / lam ^ 2) ^ (ν.re / 2) *
            ‖WithLp.toLp 2 (bravaisVec (d := d) A m - r)‖ ^ (-ν.re) by
          rw [hrpow_sq]; ring]

private def dualGaussIntegrand {d n : ℕ} (hn : n ≤ d) (A : Matrix (Fin n) (Fin n) ℝ)
    (lam : ℝ) (ν : ℂ) (r : Fin d → ℝ) (l : Fin n → ℤ) (t : ℝ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I *
      ∑ i : Fin n, (bravaisDualVec A l i : ℂ) * ((projPar hn r i : ℝ) : ℂ)) *
    (2 * (t : ℂ) ^ (-((n : ℂ) - ν) - 1) *
      Complex.exp (-Real.pi * ((‖WithLp.toLp 2 (lam • bravaisDualVec A l)‖ ^ 2 : ℝ) : ℂ) /
        (t : ℂ) ^ 2) *
      Complex.exp (-Real.pi *
        Complex.euclidSq (fun j ↦ ((projPerp hn r j : ℝ) : ℂ) / (lam : ℂ)) * (t : ℂ) ^ 2))

private lemma tsum_lowerCrandall_bravais_eq_dual_integral {d n : ℕ} (hn_pos : 0 < n) (hn : n ≤ d)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) {lam : ℝ} (hlam : 0 < lam)
    {ν : ℂ} (hν : (n : ℝ) < ν.re) (r : Fin d → ℝ) :
    (∑' m : Fin n → ℤ,
        Complex.lowerCrandall ν
          (fun i ↦ (bravaisVec (d := d) A m i - r i) / (lam : ℂ))) =
      ((lam ^ n / bravaisVolume A : ℝ) : ℂ) *
        ∫ t in Ioo (0 : ℝ) 1, ∑' l : Fin n → ℤ, dualGaussIntegrand hn A lam ν r l t := by
  have hν_pos : 0 < ν.re := (Nat.cast_pos.mpr hn_pos).trans hν
  let f_primal : (Fin n → ℤ) → ℝ → ℂ := fun m t ↦
    2 * (t : ℂ) ^ (ν - 1) *
      Complex.exp (-Real.pi *
        ((∑ i : Fin n, (A.mulVec (fun j ↦ (m j : ℝ)) i - projPar hn r i) ^ 2 : ℝ) : ℂ) *
          (t : ℂ) ^ 2 / (lam : ℂ) ^ 2) *
      Complex.exp (-Real.pi * ((∑ j : Fin (d - n), (projPerp hn r j) ^ 2 : ℝ) : ℂ) *
        (t : ℂ) ^ 2 / (lam : ℂ) ^ 2)
  let b_primal : (Fin n → ℤ) → ℝ → ℝ := fun m t ↦
    2 * t ^ (ν.re - 1) *
      Real.exp (-Real.pi * ‖(1 / lam) • WithLp.toLp 2 (bravaisVec (d := d) A m - r)‖ ^ 2 * t ^ 2)
  have hb_int : ∀ m : Fin n → ℤ, Integrable (b_primal m) (volume.restrict (Ioo 0 1)) := fun m ↦ by
    have hdom : IntegrableOn (fun t : ℝ ↦ 2 * t ^ (ν.re - 1)) (Ioo 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul 2
    refine hdom.mono' (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo) ?_
    · exact (continuousOn_const.mul
        (ContinuousOn.rpow_const continuousOn_id
          fun t ht ↦ Or.inl (Set.mem_Ioo.mp ht).1.ne')).mul
        (Real.continuous_exp.comp_continuousOn (by fun_prop))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      dsimp only [b_primal]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two
        (Real.rpow_nonneg ht.1.le _)) (Real.exp_nonneg _))]
      have hexp : Real.exp
          (-Real.pi *
            ‖(1 / lam) • WithLp.toLp 2 (bravaisVec (d := d) A m - r)‖ ^ 2 * t ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _))
          (sq_nonneg t))
      nlinarith [Real.rpow_nonneg ht.1.le (ν.re - 1)]
  have hb_eq_lc : ∀ m : Fin n → ℤ,
      (∫ t in Ioo (0 : ℝ) 1, b_primal m t) =
        Real.lowerCrandall ν.re ((1 / lam) • WithLp.toLp 2 (bravaisVec (d := d) A m - r)) := by
    intro m
    rw [Real.lowerCrandall_eq_integral hν_pos]
    dsimp only [b_primal]
    simp_rw [mul_assoc]
    exact integral_const_mul 2 _
  have hnorm_primal : ∀ m : Fin n → ℤ, ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖f_primal m t‖ ≤ b_primal m t := fun m t ht ↦ by
    dsimp only [f_primal, b_primal]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_cpow_eq_rpow_re_of_pos ht.1, Complex.sub_re, Complex.one_re,
      Complex.norm_exp, Complex.norm_exp]
    have hnorm_smul : ‖(1 / lam) • WithLp.toLp 2 (bravaisVec (d := d) A m - r)‖ ^ 2 =
        ((∑ i : Fin n, (A.mulVec (fun j ↦ (m j : ℝ)) i - projPar hn r i) ^ 2) +
          (∑ j : Fin (d - n), (projPerp hn r j) ^ 2)) / lam ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / lam), mul_pow,
        norm_sq_bravaisVec_sub hn]
      field_simp [hlam.ne']
    rw [mul_assoc (2 * t ^ (ν.re - 1)), ← Real.exp_add, hnorm_smul]
    refine le_of_eq (congrArg (2 * t ^ (ν.re - 1) * Real.exp ·) ?_)
    have hc1 : (-Real.pi *
        ((∑ i : Fin n, (A.mulVec (fun j ↦ (m j : ℝ)) i - projPar hn r i) ^ 2 : ℝ) : ℂ) *
          (t : ℂ) ^ 2 / (lam : ℂ) ^ 2).re =
        -Real.pi * (∑ i : Fin n, (A.mulVec (fun j ↦ (m j : ℝ)) i - projPar hn r i) ^ 2) *
          t ^ 2 / lam ^ 2 := by
      have : -Real.pi *
          ((∑ i : Fin n, (A.mulVec (fun j ↦ (m j : ℝ)) i - projPar hn r i) ^ 2 : ℝ) : ℂ) *
            (t : ℂ) ^ 2 / (lam : ℂ) ^ 2 =
          ((-Real.pi * (∑ i : Fin n, (A.mulVec (fun j ↦ (m j : ℝ)) i - projPar hn r i) ^ 2) *
            t ^ 2 / lam ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    have hc2 : (-Real.pi * ((∑ j : Fin (d - n), (projPerp hn r j) ^ 2 : ℝ) : ℂ) *
          (t : ℂ) ^ 2 / (lam : ℂ) ^ 2).re =
        -Real.pi * (∑ j : Fin (d - n), (projPerp hn r j) ^ 2) * t ^ 2 / lam ^ 2 := by
      have : -Real.pi * ((∑ j : Fin (d - n), (projPerp hn r j) ^ 2 : ℝ) : ℂ) *
            (t : ℂ) ^ 2 / (lam : ℂ) ^ 2 =
          ((-Real.pi * (∑ j : Fin (d - n), (projPerp hn r j) ^ 2) * t ^ 2 / lam ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [hc1, hc2]; ring
  have hlhs_int : ∀ m : Fin n → ℤ,
      Complex.lowerCrandall ν (fun i ↦ (bravaisVec (d := d) A m i - r i) / (lam : ℂ)) =
        ∫ t in Ioo (0 : ℝ) 1, f_primal m t := fun m ↦ by
    rw [Complex.lowerCrandall_eq_integral hν_pos, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    dsimp only [f_primal]
    have hsq : Complex.euclidSq (fun i ↦ (bravaisVec (d := d) A m i - r i) / (lam : ℂ)) =
        ((((∑ i : Fin n, (A.mulVec (fun j ↦ (m j : ℝ)) i - projPar hn r i) ^ 2) +
          (∑ j : Fin (d - n), (projPerp hn r j) ^ 2)) / lam ^ 2 : ℝ) : ℂ) := by
      rw [Complex.euclidSq_div_const]
      have h1 : Complex.euclidSq (fun i ↦ ((bravaisVec (d := d) A m i : ℂ) - (r i : ℂ))) =
          ((‖WithLp.toLp 2 (bravaisVec (d := d) A m - r)‖ ^ 2 : ℝ) : ℂ) := by
        simpa [Pi.sub_apply] using
          Complex.euclidSq_ofReal (WithLp.toLp 2 (bravaisVec (d := d) A m - r))
      rw [h1, norm_sq_bravaisVec_sub hn]; push_cast; rfl
    rw [hsq, mul_assoc (2 : ℂ), mul_assoc (2 : ℂ), mul_assoc ((t : ℂ) ^ (ν - 1)), ← Complex.exp_add]
    congr 3; push_cast; ring
  have hf_primal_int : ∀ m : Fin n → ℤ, Integrable (f_primal m) (volume.restrict (Ioo 0 1)) :=
    fun m ↦ by
      refine (hb_int m).mono' (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo) ?_
      · exact ((continuousOn_const.mul
          (ContinuousOn.cpow_const (Complex.continuous_ofReal.comp_continuousOn continuousOn_id)
            fun t ht ↦ Or.inl (by simpa using (Set.mem_Ioo.mp ht).1))).mul
          (Complex.continuous_exp.comp_continuousOn (by fun_prop))).mul
          (Complex.continuous_exp.comp_continuousOn (by fun_prop))
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact hnorm_primal m t ht
  have hf_primal_sum : Summable (fun m : Fin n → ℤ ↦ ∫ t in Ioo (0 : ℝ) 1, ‖f_primal m t‖) := by
    have hb_sum : Summable (fun m : Fin n → ℤ ↦ ∫ t in Ioo (0 : ℝ) 1, b_primal m t) :=
      (summable_lowerCrandall_bravais hn_pos hn hA hlam hν r).congr fun m ↦ (hb_eq_lc m).symm
    refine hb_sum.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun m ↦ ?_
    exact integral_mono_ae (hf_primal_int m).norm (hb_int m)
      (Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioo) fun t ht ↦ hnorm_primal m t ht)
  have hpois_pt : ∀ t ∈ Ioo (0 : ℝ) 1,
      (∑' m : Fin n → ℤ, f_primal m t) =
        ((lam ^ n / bravaisVolume A : ℝ) : ℂ) *
          ∑' l : Fin n → ℤ, dualGaussIntegrand hn A lam ν r l t := fun t ht ↦ by
    dsimp only [f_primal]
    simp_rw [mul_assoc (2 * (t : ℂ) ^ (ν - 1))]
    rw [tsum_mul_left, tsum_mul_right,
      Matrix.bravais_gaussian_poisson_summation A hA (projPar hn r) hlam ht.1]
    have hpref : (((lam / t) ^ n / |A.det| : ℝ) : ℂ) =
        ((lam ^ n / bravaisVolume A : ℝ) : ℂ) * (t : ℂ) ^ (-(n : ℂ)) := by
      rw [bravaisVolume_def, div_pow, Complex.cpow_neg, Complex.cpow_natCast]
      push_cast; field_simp [(Complex.ofReal_ne_zero.mpr ht.1.ne')]
    have hpow_t : (t : ℂ) ^ (ν - 1) * (t : ℂ) ^ (-(n : ℂ)) = (t : ℂ) ^ (-((n : ℂ) - ν) - 1) := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.1.ne')]; congr 1; ring
    have hlamk_sq : ∀ l : Fin n → ℤ,
        ((‖WithLp.toLp 2 (lam • bravaisDualVec A l)‖ ^ 2 : ℝ) : ℂ) =
          ((∑ i : Fin n, (A⁻¹ᵀ.mulVec (fun j ↦ (l j : ℝ)) i) ^ 2 : ℝ) : ℂ) *
            (lam : ℂ) ^ 2 := fun l ↦ by
      rw [EuclideanSpace.norm_sq_eq, bravaisDualVec_def]
      have h1 : (∑ i : Fin n,
          ‖(WithLp.toLp 2 (lam • A⁻¹ᵀ.mulVec (fun j ↦ (l j : ℝ)))).ofLp i‖ ^ 2) =
          (∑ i : Fin n, (A⁻¹ᵀ.mulVec (fun j ↦ (l j : ℝ)) i) ^ 2) * lam ^ 2 := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]; change (lam * A⁻¹ᵀ.mulVec _ i) ^ 2 = _; ring
      rw [h1]; push_cast; rfl
    have hperp_sq : Complex.euclidSq (fun j ↦ ((projPerp hn r j : ℝ) : ℂ) / (lam : ℂ)) =
        ((∑ j : Fin (d - n), (projPerp hn r j) ^ 2 : ℝ) : ℂ) / (lam : ℂ) ^ 2 := by
      rw [Complex.euclidSq_div_const, Complex.euclidSq_def]; push_cast; rfl
    have hrearr : ∀ (S E : ℂ),
        2 * (t : ℂ) ^ (ν - 1) *
          ((((lam ^ n / bravaisVolume A : ℝ) : ℂ) * (t : ℂ) ^ (-(n : ℂ)) * S) * E) =
        ((lam ^ n / bravaisVolume A : ℝ) : ℂ) *
          ((2 * (t : ℂ) ^ (-((n : ℂ) - ν) - 1)) * S * E) := fun S E ↦ by
      calc 2 * (t : ℂ) ^ (ν - 1) *
            ((((lam ^ n / bravaisVolume A : ℝ) : ℂ) * (t : ℂ) ^ (-(n : ℂ)) * S) * E)
          = ((lam ^ n / bravaisVolume A : ℝ) : ℂ) *
              ((2 * ((t : ℂ) ^ (ν - 1) * (t : ℂ) ^ (-(n : ℂ)))) * S * E) := by ring
        _ = ((lam ^ n / bravaisVolume A : ℝ) : ℂ) *
              ((2 * (t : ℂ) ^ (-((n : ℂ) - ν) - 1)) * S * E) := by rw [hpow_t]
    rw [hpref, hrearr]
    congr 1
    rw [← tsum_mul_left, ← tsum_mul_right]
    refine tsum_congr fun l ↦ ?_
    rw [dualGaussIntegrand, hlamk_sq l, hperp_sq]
    simp_rw [bravaisDualVec_def]
    have he1 : -Real.pi *
        (((∑ i : Fin n, (A⁻¹ᵀ.mulVec (fun j ↦ (l j : ℝ)) i) ^ 2 : ℝ) : ℂ) * (lam : ℂ) ^ 2) /
          (t : ℂ) ^ 2 =
        -Real.pi * ((∑ i : Fin n, (A⁻¹ᵀ.mulVec (fun j ↦ (l j : ℝ)) i) ^ 2 : ℝ) : ℂ) *
          (lam : ℂ) ^ 2 / (t : ℂ) ^ 2 := by ring
    have he2 : -Real.pi *
        (((∑ j : Fin (d - n), (projPerp hn r j) ^ 2 : ℝ) : ℂ) / (lam : ℂ) ^ 2) * (t : ℂ) ^ 2 =
        -Real.pi * ((∑ j : Fin (d - n), (projPerp hn r j) ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 /
          (lam : ℂ) ^ 2 := by ring
    rw [he1, he2]
    push_cast; ring
  simp_rw [hlhs_int]
  rw [integral_tsum_of_summable_integral_norm hf_primal_int hf_primal_sum,
    setIntegral_congr_fun measurableSet_Ioo hpois_pt, integral_const_mul]

private noncomputable def dualLatticeEquiv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.det ≠ 0) : (Fin n → ℤ) ≃ ↑(bravaisDualLattice A) :=
  (Equiv.ofInjective _ (bravaisDualVec_injective hA)).trans
    (setEqEquiv (bravaisDualLattice_def A).symm)

@[simp]
private lemma coe_dualLatticeEquiv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.det ≠ 0) (l : Fin n → ℤ) :
    ((dualLatticeEquiv hA l : ↑(bravaisDualLattice A)) : Fin n → ℝ) = bravaisDualVec A l :=
  rfl

private def dualGaussBound {d n : ℕ} (hn : n ≤ d) (A : Matrix (Fin n) (Fin n) ℝ)
    (lam : ℝ) (ν : ℂ) (r : Fin d → ℝ) (l : Fin n → ℤ) (t : ℝ) : ℝ :=
  2 * t ^ (-((n : ℝ) - ν.re) - 1) *
    Real.exp (-Real.pi * ‖WithLp.toLp 2 (lam • bravaisDualVec A l)‖ ^ 2 / t ^ 2) *
    Real.exp (-Real.pi * ‖WithLp.toLp 2 (fun j ↦ projPerp hn r j / lam)‖ ^ 2 * t ^ 2)

private lemma integrable_dualGaussBound {d n : ℕ} (hn : n ≤ d)
    (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) {ν : ℂ} (hν : (n : ℝ) < ν.re)
    (r : Fin d → ℝ) (l : Fin n → ℤ) :
    Integrable (dualGaussBound hn A lam ν r l) (volume.restrict (Ioo 0 1)) := by
  have hdom : IntegrableOn (fun t : ℝ ↦ 2 * t ^ (-((n : ℝ) - ν.re) - 1)) (Ioo 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul 2
  refine hdom.mono' (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo) ?_
  · unfold dualGaussBound
    refine ((continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id
        fun t ht ↦ Or.inl (Set.mem_Ioo.mp ht).1.ne')).mul
      (Real.continuous_exp.comp_continuousOn ?_)).mul
      (Real.continuous_exp.comp_continuousOn (by fun_prop))
    exact ContinuousOn.div continuousOn_const (continuousOn_id.pow 2)
      fun t ht ↦ pow_ne_zero 2 (Set.mem_Ioo.mp ht).1.ne'
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [dualGaussBound, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg zero_le_two (Real.rpow_nonneg ht.1.le _)) (Real.exp_nonneg _))
      (Real.exp_nonneg _))]
    have he1 : Real.exp (-Real.pi * ‖WithLp.toLp 2 (lam • bravaisDualVec A l)‖ ^ 2 / t ^ 2) ≤
        1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _))
        (sq_nonneg t))
    have he2 : Real.exp (-Real.pi * ‖WithLp.toLp 2 (fun j ↦ projPerp hn r j / lam)‖ ^ 2 *
        t ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _))
        (sq_nonneg t))
    have htp_nn : 0 ≤ 2 * t ^ (-((n : ℝ) - ν.re) - 1) :=
      mul_nonneg zero_le_two (Real.rpow_nonneg ht.1.le _)
    calc 2 * t ^ (-((n : ℝ) - ν.re) - 1) *
          Real.exp (-Real.pi * ‖WithLp.toLp 2 (lam • bravaisDualVec A l)‖ ^ 2 / t ^ 2) *
          Real.exp (-Real.pi * ‖WithLp.toLp 2 (fun j ↦ projPerp hn r j / lam)‖ ^ 2 * t ^ 2)
        ≤ (2 * t ^ (-((n : ℝ) - ν.re) - 1) * 1) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left he1 htp_nn) he2
            (Real.exp_nonneg _) (mul_nonneg htp_nn zero_le_one)
      _ = 2 * t ^ (-((n : ℝ) - ν.re) - 1) := by ring

private lemma norm_dualGaussIntegrand_le {d n : ℕ} (hn : n ≤ d)
    (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (ν : ℂ) (r : Fin d → ℝ)
    (l : Fin n → ℤ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖dualGaussIntegrand hn A lam ν r l t‖ ≤ dualGaussBound hn A lam ν r l t := by
  rw [dualGaussIntegrand, dualGaussBound]
  have hexp1 : ‖Complex.exp (-2 * Real.pi * Complex.I *
      ∑ i : Fin n, (bravaisDualVec A l i : ℂ) * ((projPar hn r i : ℝ) : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have : -2 * Real.pi * Complex.I *
        ∑ i : Fin n, (bravaisDualVec A l i : ℂ) * ((projPar hn r i : ℝ) : ℂ) =
        ((-2 * Real.pi * ∑ i : Fin n, bravaisDualVec A l i * projPar hn r i : ℝ) : ℂ) *
          Complex.I := by push_cast; ring
    rw [this, re_ofReal_mul_I, Real.exp_zero]
  rw [norm_mul, hexp1, one_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_cpow_eq_rpow_re_of_pos ht.1, Complex.norm_exp, Complex.norm_exp]
  have he_pow : (-((n : ℂ) - ν) - 1).re = -((n : ℝ) - ν.re) - 1 := by simp
  have he_e1 : (-Real.pi * ((‖WithLp.toLp 2 (lam • bravaisDualVec A l)‖ ^ 2 : ℝ) : ℂ) /
      (t : ℂ) ^ 2).re =
      -Real.pi * ‖WithLp.toLp 2 (lam • bravaisDualVec A l)‖ ^ 2 / t ^ 2 := by
    have : -Real.pi * ((‖WithLp.toLp 2 (lam • bravaisDualVec A l)‖ ^ 2 : ℝ) : ℂ) / (t : ℂ) ^ 2 =
        ((-Real.pi * ‖WithLp.toLp 2 (lam • bravaisDualVec A l)‖ ^ 2 / t ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.ofReal_re]
  have he_e2 : (-Real.pi * Complex.euclidSq (fun j ↦ ((projPerp hn r j : ℝ) : ℂ) / (lam : ℂ)) *
      (t : ℂ) ^ 2).re =
      -Real.pi * ‖WithLp.toLp 2 (fun j ↦ projPerp hn r j / lam)‖ ^ 2 * t ^ 2 := by
    have hsq : Complex.euclidSq (fun j ↦ ((projPerp hn r j : ℝ) : ℂ) / (lam : ℂ)) =
        ((‖WithLp.toLp 2 (fun j ↦ projPerp hn r j / lam)‖ ^ 2 : ℝ) : ℂ) := by
      simpa using Complex.euclidSq_ofReal (WithLp.toLp 2 (fun j ↦ projPerp hn r j / lam))
    have : -Real.pi * Complex.euclidSq (fun j ↦ ((projPerp hn r j : ℝ) : ℂ) / (lam : ℂ)) *
          (t : ℂ) ^ 2 =
        ((-Real.pi * ‖WithLp.toLp 2 (fun j ↦ projPerp hn r j / lam)‖ ^ 2 * t ^ 2 : ℝ) : ℂ) := by
      rw [hsq]; push_cast; ring
    rw [this, Complex.ofReal_re]
  rw [he_pow, he_e1, he_e2]

private lemma integrable_dualGaussIntegrand {d n : ℕ} (hn : n ≤ d)
    (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) {ν : ℂ} (hν : (n : ℝ) < ν.re)
    (r : Fin d → ℝ) (l : Fin n → ℤ) :
    Integrable (dualGaussIntegrand hn A lam ν r l) (volume.restrict (Ioo 0 1)) := by
  refine (integrable_dualGaussBound hn A lam hν r l).mono'
    (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo) ?_
  · unfold dualGaussIntegrand
    refine continuousOn_const.mul (((continuousOn_const.mul
      (ContinuousOn.cpow_const (Complex.continuous_ofReal.comp_continuousOn continuousOn_id)
        fun t ht ↦ Or.inl (by simpa using (Set.mem_Ioo.mp ht).1))).mul
      (Complex.continuous_exp.comp_continuousOn ?_)).mul
      (Complex.continuous_exp.comp_continuousOn (by fun_prop)))
    exact ContinuousOn.div continuousOn_const
      ((Complex.continuous_ofReal.comp_continuousOn continuousOn_id).pow 2)
      fun t ht ↦ pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (Set.mem_Ioo.mp ht).1.ne')
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact norm_dualGaussIntegrand_le hn A lam ν r l ht

private lemma summable_integral_norm_dualGaussIntegrand {d n : ℕ} (hn : n ≤ d)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) {lam : ℝ} (hlam : 0 < lam)
    {ν : ℂ} (hν : (n : ℝ) < ν.re) (r : Fin d → ℝ) :
    Summable (fun l : Fin n → ℤ ↦
      ∫ t in Ioo (0 : ℝ) 1, ‖dualGaussIntegrand hn A lam ν r l t‖) := by
  have hb_dual_eq : ∀ l : Fin n → ℤ,
      (∫ t in Ioo (0 : ℝ) 1, dualGaussBound hn A lam ν r l t) =
        Real.incompleteBessel ((n : ℝ) - ν.re) (WithLp.toLp 2 (lam • bravaisDualVec A l))
          (WithLp.toLp 2 (fun j ↦ projPerp hn r j / lam)) := fun l ↦ by
    rw [Real.incompleteBessel_eq_integral (Or.inr (by linarith)), ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by rw [dualGaussBound]; ring
  have h_sum_b : Summable (fun l : Fin n → ℤ ↦
      ∫ t in Ioo (0 : ℝ) 1, dualGaussBound hn A lam ν r l t) := by
    have hpoles : n = d ∨ ∀ j : ℕ, ((ν.re : ℂ) - (n : ℂ) + 2 * (j : ℂ)) ≠ 0 := by
      right; intro j hj
      have hre := congrArg Complex.re hj
      simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.natCast_re,
        Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.natCast_im, mul_zero,
        sub_zero, Complex.zero_re] at hre
      linarith
    rcases exists_local_bound_incompleteBessel_dual hn hA hlam hpoles (ofRealPi r) with
      ⟨M, hM_sum, hM_bnd⟩
    have hbij := (dualLatticeEquiv hA).summable_iff.mpr hM_sum
    refine hbij.of_nonneg_of_le (fun l ↦ setIntegral_nonneg measurableSet_Ioo
      fun t ht ↦ by
        rw [dualGaussBound]
        exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg ht.1.le _))
          (Real.exp_nonneg _)) (Real.exp_nonneg _)) fun l ↦ ?_
    rw [hb_dual_eq l]
    have hb0 := hM_bnd (dualLatticeEquiv hA l) (ofRealPi r) (mem_closedBall_self zero_le_one)
    simp only [Function.comp_apply, coe_dualLatticeEquiv] at hb0 ⊢
    have hexp_norm : ‖Complex.exp (-2 * Real.pi * Complex.I *
        ∑ i : Fin n, (bravaisDualVec A l i : ℂ) * projPar hn (ofRealPi r) i)‖ = 1 := by
      rw [Complex.norm_exp]
      have hre0 : (-2 * Real.pi * Complex.I *
          ∑ i : Fin n, (bravaisDualVec A l i : ℂ) * ((projPar hn r i : ℝ) : ℂ)).re = 0 := by
        have : -2 * Real.pi * Complex.I *
            ∑ i : Fin n, (bravaisDualVec A l i : ℂ) * ((projPar hn r i : ℝ) : ℂ) =
            ((-2 * Real.pi * ∑ i : Fin n, bravaisDualVec A l i * projPar hn r i : ℝ) : ℂ) *
              Complex.I := by push_cast; ring
        rw [this, re_ofReal_mul_I]
      have hre0' := congrArg Real.exp hre0
      simp [projPar_def] at hre0' ⊢
    rw [norm_mul, hexp_norm, one_mul] at hb0
    have hcast_ib : (Real.incompleteBessel ((n : ℝ) - ν.re)
        (WithLp.toLp 2 (lam • bravaisDualVec A l))
        (WithLp.toLp 2 (fun j ↦ projPerp hn r j / lam)) : ℂ) =
        Complex.incompleteBessel ((n : ℂ) - (ν.re : ℂ))
          (WithLp.toLp 2 (lam • bravaisDualVec A l))
          (fun j ↦ projPerp hn (ofRealPi r) j / (lam : ℂ)) := by
      rw [Real.ofReal_incompleteBessel]; congr 1
      · push_cast; rfl
      · ext j; simp [projPerp_def]
    exact (le_abs_self _).trans
      (by rw [← Real.norm_eq_abs, ← Complex.norm_real, hcast_ib]; exact hb0)
  exact h_sum_b.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun l ↦
    integral_mono_ae (integrable_dualGaussIntegrand hn A lam hν r l).norm
      (integrable_dualGaussBound hn A lam hν r l)
      (Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioo) fun t ht ↦
        norm_dualGaussIntegrand_le hn A lam ν r l ht)

private lemma integral_dualGaussIntegrand_eq {d n : ℕ} (hn : n ≤ d)
    (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) {ν : ℂ} (hν : (n : ℝ) < ν.re)
    (r : Fin d → ℝ) (l : Fin n → ℤ) :
    (∫ t in Ioo (0 : ℝ) 1, dualGaussIntegrand hn A lam ν r l t) =
      Complex.exp (-2 * Real.pi * Complex.I *
        ∑ i : Fin n, (bravaisDualVec A l i : ℂ) * ((projPar hn r i : ℝ) : ℂ)) *
      Complex.incompleteBessel ((n : ℂ) - ν)
        (WithLp.toLp 2 (lam • bravaisDualVec A l))
        (fun j ↦ ((projPerp hn r j : ℝ) : ℂ) / (lam : ℂ)) := by
  unfold dualGaussIntegrand
  rw [integral_const_mul]
  congr 1
  rw [Complex.incompleteBessel_eq_integral (Or.inr (by simp; linarith)), ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by ring

private lemma tsum_lowerCrandall_bravais_eq_dual {d n : ℕ} (hn_pos : 0 < n) (hn : n ≤ d)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) {lam : ℝ} (hlam : 0 < lam)
    {ν : ℂ} (hν : (n : ℝ) < ν.re) (r : Fin d → ℝ) :
    (∑' m : Fin n → ℤ,
        Complex.lowerCrandall ν
          (fun i ↦ (bravaisVec (d := d) A m i - r i) / (lam : ℂ))) =
      ((lam ^ n / bravaisVolume A : ℝ) : ℂ) *
        ∑' k : ↑(bravaisDualLattice A),
          Complex.exp (-2 * Real.pi * Complex.I *
            ∑ i : Fin n, ((k : Fin n → ℝ) i : ℂ) * ((projPar hn r i : ℝ) : ℂ)) *
          Complex.incompleteBessel ((n : ℂ) - ν)
            (WithLp.toLp 2 (lam • (k : Fin n → ℝ)))
            (fun j ↦ ((projPerp hn r j : ℝ) : ℂ) / (lam : ℂ)) := by
  rw [tsum_lowerCrandall_bravais_eq_dual_integral hn_pos hn hA hlam hν r]
  congr 1
  rw [← integral_tsum_of_summable_integral_norm
      (integrable_dualGaussIntegrand hn A lam hν r)
      (summable_integral_norm_dualGaussIntegrand hn hA hlam hν r),
    ← (dualLatticeEquiv hA).tsum_eq]
  refine tsum_congr fun l ↦ ?_
  rw [integral_dualGaussIntegrand_eq hn A lam hν r l, coe_dualLatticeEquiv]

private lemma norm_sub_cpow_eq_crandall_add {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {ν : ℂ} (hν_pos : 0 < ν.re) {z r : Fin d → ℝ} (hzr : z ≠ r) :
    ((‖WithLp.toLp 2 (z - r)‖ : ℝ) : ℂ) ^ (-ν) =
      (((Real.pi / lam ^ 2 : ℝ) : ℂ) ^ (ν / 2) / Complex.Gamma (ν / 2)) *
        (Complex.upperCrandall ν (fun i ↦ (z i - r i) / (lam : ℂ)) +
          Complex.lowerCrandall ν (fun i ↦ (z i - r i) / (lam : ℂ))) := by
  have hgam_ne : Complex.Gamma (ν / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hpilam_pos : 0 < Real.pi / lam ^ 2 := by positivity
  have hpilam_ne : ((Real.pi / lam ^ 2 : ℝ) : ℂ) ^ (ν / 2) ≠ 0 := by
    intro h0
    have hn0 := congrArg norm h0
    rw [norm_zero, Complex.norm_cpow_eq_rpow_re_of_pos hpilam_pos] at hn0
    exact (Real.rpow_pos_of_pos hpilam_pos _).ne' hn0
  have hx_ne : WithLp.toLp 2 (z - r) ≠ 0 :=
    fun h0 ↦ sub_ne_zero.mpr hzr (congrArg WithLp.ofLp h0)
  have hcone : Complex.inComplexCone (fun i ↦ ((z i : ℂ) - (r i : ℂ))) := by
    simpa [Pi.sub_apply] using Complex.inComplexCone_ofReal hx_ne
  have hul := Complex.upperCrandall_add_lowerCrandall hν_pos hlam hcone
  have hsq : Complex.euclidSq (fun i ↦ ((z i : ℂ) - (r i : ℂ))) =
      ((‖WithLp.toLp 2 (z - r)‖ : ℝ) : ℂ) ^ (2 : ℕ) := by
    simpa [Pi.sub_apply] using Complex.euclidSq_ofReal (WithLp.toLp 2 (z - r))
  have hpow : (((‖WithLp.toLp 2 (z - r)‖ : ℝ) : ℂ) ^ (2 : ℕ)) ^ (-ν / 2) =
      ((‖WithLp.toLp 2 (z - r)‖ : ℝ) : ℂ) ^ (-ν) := by
    have hx_pos : 0 < ‖WithLp.toLp 2 (z - r)‖ := norm_pos_iff.mpr hx_ne
    rw [← Complex.ofReal_pow,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hx_pos.ne')),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne'),
      ← Complex.ofReal_log (sq_pos_of_pos hx_pos).le, ← Complex.ofReal_log hx_pos.le,
      Real.log_pow]
    congr 1; push_cast; ring
  rw [hul, hsq, hpow]
  field_simp [hgam_ne, hpilam_ne]

private noncomputable def primalLatticeEquiv {d n : ℕ} (hn : n ≤ d)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) :
    (Fin n → ℤ) ≃ ↑(bravaisLattice (d := d) A) :=
  (Equiv.ofInjective _ (bravaisVec_injective hn hA)).trans
    (setEqEquiv (bravaisLattice_def (d := d) A).symm)

@[simp]
private lemma coe_primalLatticeEquiv {d n : ℕ} (hn : n ≤ d)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) (m : Fin n → ℤ) :
    ((primalLatticeEquiv hn hA m : ↑(bravaisLattice (d := d) A)) : Fin d → ℝ) =
      bravaisVec (d := d) A m :=
  rfl

attribute [irreducible] primalLatticeEquiv

private lemma summable_lowerCrandall_bravais_far {d n : ℕ} (hn_pos : 0 < n) (hn : n ≤ d)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) (L_near : Finset (Fin d → ℝ))
    {lam : ℝ} (hlam : 0 < lam) {ν : ℂ} (hν : (n : ℝ) < ν.re) (r : Fin d → ℝ) :
    Summable (fun z : ↑(bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ))) ↦
      Complex.lowerCrandall ν (fun i ↦ ((z : Fin d → ℝ) i - r i) / (lam : ℂ))) := by
  have hν_pos : 0 < ν.re := (Nat.cast_pos.mpr hn_pos).trans hν
  have hL : ∀ z : ↑(bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ))),
      ∃ m : Fin n → ℤ, bravaisVec (d := d) A m = z.1 := fun ⟨w, hw⟩ ↦ by
    have hz : w ∈ bravaisLattice (d := d) A := hw.1
    rwa [bravaisLattice_def] at hz
  let emb : ↑(bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ))) → (Fin n → ℤ) :=
    fun z ↦ Exists.choose (hL z)
  have hemb : ∀ z, bravaisVec (d := d) A (emb z) = z.1 := fun z ↦ Exists.choose_spec (hL z)
  have hinj : Function.Injective emb := fun z₁ z₂ h ↦ Subtype.ext (by
    rw [← hemb z₁, ← hemb z₂, h])
  have hdom : Summable (fun z : ↑(bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ))) ↦
      Real.lowerCrandall ν.re
        ((1 / lam) • WithLp.toLp 2 (bravaisVec (d := d) A (emb z) - r))) :=
    (summable_lowerCrandall_bravais hn_pos hn hA hlam hν r).comp_injective hinj
  refine Summable.of_norm_bounded hdom fun z ↦ ?_
  have heq : (fun i : Fin d ↦ (((z : Fin d → ℝ) i : ℂ) - (r i : ℂ)) / (lam : ℂ)) =
      ofRealPi (fun i ↦ (bravaisVec (d := d) A (emb z) i - r i) / lam) := by
    funext i
    rw [← hemb z, ofRealPi_apply, Complex.ofReal_div, Complex.ofReal_sub]
  rw [heq]
  refine (norm_lowerCrandall_ofRealPi_le_real hν_pos _).trans_eq ?_
  refine congrArg (Real.lowerCrandall ν.re) ((WithLp.ofLp_injective 2) (funext fun i ↦ ?_))
  change (bravaisVec (d := d) A (emb z) i - r i) / lam =
    (1 / lam) * (bravaisVec (d := d) A (emb z) i - r i)
  ring

private lemma tsum_lowerCrandall_bravais_split {d n : ℕ} (hn_pos : 0 < n) (hn : n ≤ d)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) {L_near : Finset (Fin d → ℝ)}
    (hnear : (L_near : Set (Fin d → ℝ)) ⊆ bravaisLattice (d := d) A)
    {lam : ℝ} (hlam : 0 < lam) {ν : ℂ} (hν : (n : ℝ) < ν.re) (r : Fin d → ℝ) :
    (∑' m : Fin n → ℤ,
        Complex.lowerCrandall ν (fun i ↦ (bravaisVec (d := d) A m i - r i) / (lam : ℂ))) =
      (∑ z ∈ L_near,
          Complex.lowerCrandall ν (fun i ↦ (z i - r i) / (lam : ℂ))) +
        (∑' z : ↑(bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ))),
          Complex.lowerCrandall ν (fun i ↦ ((z : Fin d → ℝ) i - r i) / (lam : ℂ))) := by
  let f_lc : (Fin d → ℝ) → ℂ := fun z ↦
    Complex.lowerCrandall ν (fun i ↦ (z i - r i) / (lam : ℂ))
  have heq_tsum : (∑' m : Fin n → ℤ, f_lc (bravaisVec (d := d) A m)) =
      ∑' z : ↑(bravaisLattice (d := d) A), f_lc z.1 := by
    calc (∑' m : Fin n → ℤ, f_lc (bravaisVec (d := d) A m))
        = ∑' m : Fin n → ℤ, f_lc (primalLatticeEquiv hn hA m).1 :=
            tsum_congr fun m ↦ by rw [coe_primalLatticeEquiv]
      _ = ∑' z : ↑(bravaisLattice (d := d) A), f_lc z.1 :=
            (primalLatticeEquiv hn hA).tsum_eq (fun z ↦ f_lc z.1)
  change (∑' m : Fin n → ℤ, f_lc (bravaisVec (d := d) A m)) =
    (∑ z ∈ L_near, f_lc z) +
      (∑' z : ↑(bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ))), f_lc z.1)
  rw [heq_tsum]
  have hunion : (L_near : Set (Fin d → ℝ)) ∪
      (bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ))) =
      bravaisLattice (d := d) A :=
    Set.union_sdiff_cancel hnear
  have hs1 : Summable (fun z : ↑(L_near : Set (Fin d → ℝ)) ↦ f_lc z.1) :=
    (Finset.finite_toSet L_near).summable f_lc
  have hu : (∑' z : ↑((L_near : Set (Fin d → ℝ)) ∪
        (bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ)))), f_lc z.1) =
      (∑' z : ↑(L_near : Set (Fin d → ℝ)), f_lc z.1) +
        (∑' z : ↑(bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ))), f_lc z.1) :=
    Summable.tsum_union_of_disjoint disjoint_sdiff_self_right hs1
      (summable_lowerCrandall_bravais_far hn_pos hn hA L_near hlam hν r)
  have hfin_eq : (∑' z : ↑(L_near : Set (Fin d → ℝ)), f_lc z.1) = ∑ z ∈ L_near, f_lc z := by
    let e_fin : ↥L_near ≃ ↑(L_near : Set (Fin d → ℝ)) :=
      ⟨fun x ↦ ⟨x.1, Finset.mem_coe.mpr x.2⟩, fun x ↦ ⟨x.1, Finset.mem_coe.mp x.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← e_fin.tsum_eq, tsum_fintype]
    exact Finset.sum_coe_sort L_near f_lc
  rw [← (setEqEquiv hunion).tsum_eq (fun z ↦ f_lc z.1)]
  change (∑' z : ↑((L_near : Set (Fin d → ℝ)) ∪
      (bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ)))), f_lc z.1) = _
  rw [hu, hfin_eq]

/-- **Theorem 2.6 at $\bm\alpha = \bm 0$ (Crandall Representation of $Z_{L_{\mathrm{far}}, \nu}$)**
(`thm:crandall`, `main.tex` lines 401–474): for $\mathrm{Re}(\nu) > n$, $\lambda > 0$,
$\det A \neq 0$, $L_{\mathrm{near}} \subseteq L$ finite, and $\bm r \notin L_{\mathrm{far}} =
L \setminus L_{\mathrm{near}}$, `crandallZeta` evaluated at `ofRealPi r` equals `setZeta L_far ν r`.
-/
theorem crandallZeta_ofRealPi_eq_setZeta {d n : ℕ} (hn_pos : 0 < n) (hn : n ≤ d)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) {L_near : Finset (Fin d → ℝ)}
    (hnear : (L_near : Set (Fin d → ℝ)) ⊆ bravaisLattice (d := d) A)
    {lam : ℝ} (hlam : 0 < lam) {ν : ℂ} (hν : (n : ℝ) < ν.re)
    {r : Fin d → ℝ} (hr : r ∉ bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ))) :
    crandallZeta hn A L_near lam ν (ofRealPi r) =
      setZeta (bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ))) ν r := by
  have hν_pos : 0 < ν.re := (Nat.cast_pos.mpr hn_pos).trans hν
  have hsum_up_far : Summable (fun z : ↑(bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ))) ↦
      Complex.upperCrandall ν (fun i ↦ ((z : Fin d → ℝ) i - r i) / (lam : ℂ))) := by
    rcases exists_local_bound_upperCrandall_far hn hA L_near hlam ν
      (ofRealPi_mem_farConeDomain hr) with ⟨δ, hδ, M, _, hM, hb⟩
    exact Summable.of_norm_bounded hM fun z ↦ hb z (ofRealPi r) (mem_closedBall_self hδ.le)
  have hsum_lc_far := summable_lowerCrandall_bravais_far hn_pos hn hA L_near hlam hν r
  have hpoint : ∀ z : ↑(bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ))),
      ((‖WithLp.toLp 2 ((z : Fin d → ℝ) - r)‖ : ℝ) : ℂ) ^ (-ν) =
        (((Real.pi / lam ^ 2 : ℝ) : ℂ) ^ (ν / 2) / Complex.Gamma (ν / 2)) *
          (Complex.upperCrandall ν (fun i ↦ ((z : Fin d → ℝ) i - r i) / (lam : ℂ)) +
            Complex.lowerCrandall ν (fun i ↦ ((z : Fin d → ℝ) i - r i) / (lam : ℂ))) :=
    fun z ↦ norm_sub_cpow_eq_crandall_add hlam hν_pos (fun heq ↦ hr (heq ▸ z.2))
  rw [setZeta_of_notMem ν hr, tsum_congr hpoint,
    tsum_mul_left, hsum_up_far.tsum_add hsum_lc_far, crandallZeta_def]
  have hdual := tsum_lowerCrandall_bravais_eq_dual hn_pos hn hA hlam hν r
  rw [tsum_lowerCrandall_bravais_split hn_pos hn hA hnear hlam hν r] at hdual
  have hlc_eq := eq_neg_add_of_add_eq hdual
  simp only [ofRealPi_apply, projPar_def, projPerp_def] at hlc_eq ⊢
  rw [hlc_eq]
  congr 1
  abel


/-! ### 2. Multi-Index Derivatives of `crandallZeta` and `setZeta` (Theorem 2.6) -/

private lemma exists_pos_coord_of_degree_succ {d : ℕ} {α : MultiIndex d} {k : ℕ}
    (h : α.degree = k + 1) :
    ∃ (i : Fin d) (β : MultiIndex d), α = Pi.single i 1 + β ∧ β.degree = k := by
  have hex : ∃ i : Fin d, 0 < α i := by
    by_contra! hall
    have h0 : α.degree = 0 :=
      Finset.sum_eq_zero fun j _ ↦ le_antisymm (hall j) (Nat.zero_le _)
    omega
  rcases hex with ⟨i, hi⟩
  let β : MultiIndex d := α - Pi.single (M := fun _ : Fin d ↦ ℕ) i 1
  have hα : α = Pi.single (M := fun _ : Fin d ↦ ℕ) i 1 + β := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [β]; omega
    · simp [β, hj]
  have hdeg : β.degree = k := by
    have hsum : α.degree = ∑ j : Fin d, (Pi.single (M := fun _ : Fin d ↦ ℕ) i 1 + β) j := by
      rw [← hα]; rfl
    simp only [Pi.add_apply, Finset.sum_add_distrib] at hsum
    have hs1 : (∑ j : Fin d, (Pi.single (M := fun _ : Fin d ↦ ℕ) i 1) j) = 1 := by simp
    have hs2 : (∑ j : Fin d, β j) = β.degree := rfl
    omega
  exact ⟨i, β, hα, hdeg⟩

private lemma differentiableOn_partialDerivVec {d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {g : (Fin d → ℂ) → ℂ} (hg : DifferentiableOn ℂ g U) (α : MultiIndex d) :
    DifferentiableOn ℂ (partialDerivVec ℂ α g) U := by
  refine ((Complex.differentiableOn_holomorphicTaylorCoeff hU hg α).const_smul
    (α.factorial : ℂ)).congr fun u hu ↦ ?_
  exact partialDerivVec_eq_factorial_smul_holomorphicTaylorCoeff
    (hg.analyticAt_of_finiteDimensional (hU.mem_nhds hu)) α

private lemma partialDerivVec_finset_sum {ι : Type*} {d : ℕ} (s : Finset ι)
    {f : ι → (Fin d → ℂ) → ℂ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    (hf : ∀ b ∈ s, DifferentiableOn ℂ (f b) U) (α : MultiIndex d) {u : Fin d → ℂ}
    (hu : u ∈ U) :
    partialDerivVec ℂ α (fun w ↦ ∑ b ∈ s, f b w) u =
      ∑ b ∈ s, partialDerivVec ℂ α (f b) u := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    change partialDerivVec ℂ α 0 u = 0
    exact partialDerivVec_zero_fun α u
  | insert a s ha ih =>
    have hfa : ContDiffAt ℂ α.degree (f a) u :=
      ((hf a (Finset.mem_insert_self a s)).analyticAt_of_finiteDimensional
        (hU.mem_nhds hu)).contDiffAt
    have hfs_diff : DifferentiableOn ℂ (fun w ↦ ∑ b ∈ s, f b w) U :=
      DifferentiableOn.fun_sum fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hfs : ContDiffAt ℂ α.degree (fun w ↦ ∑ b ∈ s, f b w) u :=
      (hfs_diff.analyticAt_of_finiteDimensional (hU.mem_nhds hu)).contDiffAt
    have hcongr : (fun w ↦ ∑ b ∈ insert a s, f b w) = f a + (fun w ↦ ∑ b ∈ s, f b w) := by
      ext w; simp [Finset.sum_insert ha]
    rw [hcongr, partialDerivVec_add hfa hfs,
      ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)), Finset.sum_insert ha]

private lemma partialDerivVec_comp_sub_div {d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {g : (Fin d → ℂ) → ℂ} (hg : DifferentiableOn ℂ g U) (c : Fin d → ℂ) {a : ℂ} (_ha : a ≠ 0)
    (α : MultiIndex d) {u : Fin d → ℂ} (hu : (fun i ↦ (c i - u i) / a) ∈ U) :
    partialDerivVec ℂ α (fun w ↦ g (fun i ↦ (c i - w i) / a)) u =
      (-a⁻¹) ^ α.degree * partialDerivVec ℂ α g (fun i ↦ (c i - u i) / a) := by
  let φ : (Fin d → ℂ) → (Fin d → ℂ) := fun w i ↦ (c i - w i) / a
  have hφ_cont : Continuous φ := (differentiable_sub_div_const c a).continuous
  have hφ_fderiv : ∀ w : Fin d → ℂ,
      HasFDerivAt φ ((-a⁻¹) • ContinuousLinearMap.id ℂ (Fin d → ℂ)) w := fun w ↦ by
    have hlin := (hasFDerivAt_const (fun i : Fin d ↦ c i / a) w).add
      (((-a⁻¹) • ContinuousLinearMap.id ℂ (Fin d → ℂ)).hasFDerivAt (x := w))
    rw [zero_add] at hlin
    refine hlin.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    ext i
    simp [φ, div_eq_mul_inv]; ring
  suffices ∀ (k : ℕ) (γ : MultiIndex d), γ.degree = k →
      ∀ w : Fin d → ℂ, φ w ∈ U →
        partialDerivVec ℂ γ (g ∘ φ) w = (-a⁻¹) ^ k * partialDerivVec ℂ γ g (φ w) from
    this α.degree α rfl u hu
  intro k; induction k with
  | zero =>
    intro γ hγ w _
    obtain rfl := MultiIndex.eq_zero_of_degree_eq_zero hγ
    simp [partialDerivVec_zero, Function.comp_apply]
  | succ k ih =>
    intro γ hγ w hw
    rcases exists_pos_coord_of_degree_succ hγ with ⟨i, β, rfl, hβ⟩
    let V : Set (Fin d → ℂ) := φ ⁻¹' U
    have hV_open : IsOpen V := hU.preimage hφ_cont
    have hgφ_diff : DifferentiableOn ℂ (g ∘ φ) V :=
      hg.comp (fun y _ ↦ (hφ_fderiv y).differentiableAt.differentiableWithinAt)
        (mapsTo_preimage _ _)
    have hgφ_cd : ContDiffAt ℂ (β.degree + 1 : ℕ) (g ∘ φ) w :=
      (hgφ_diff.analyticAt_of_finiteDimensional (hV_open.mem_nhds hw)).contDiffAt
    have hg_cd : ContDiffAt ℂ (β.degree + 1 : ℕ) g (φ w) :=
      (hg.analyticAt_of_finiteDimensional (hU.mem_nhds hw)).contDiffAt
    rw [partialDerivVec_single_add i β hgφ_cd]
    have hev : partialDerivVec ℂ β (g ∘ φ) =ᶠ[𝓝 w]
        fun y ↦ (-a⁻¹) ^ k * (partialDerivVec ℂ β g ∘ φ) y := by
      filter_upwards [hV_open.mem_nhds hw] with y hy
      exact ih β hβ y hy
    rw [hev.fderiv_eq]
    have hG_diff : DifferentiableAt ℂ (partialDerivVec ℂ β g) (φ w) :=
      (differentiableOn_partialDerivVec hU hg β).differentiableAt (hU.mem_nhds hw)
    have hcomp := (hG_diff.hasFDerivAt.comp w (hφ_fderiv w)).const_mul ((-a⁻¹) ^ k)
    rw [hcomp.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, map_smul,
      ← partialDerivVec_single_add i β hg_cd, pow_succ]
    ring

private lemma partialDerivVec_comp_div {d : ℕ} {g : (Fin d → ℂ) → ℂ} (hg : Differentiable ℂ g)
    {a : ℂ} (ha : a ≠ 0) (α : MultiIndex d) (u : Fin d → ℂ) :
    partialDerivVec ℂ α (fun w ↦ g (fun i ↦ w i / a)) u =
      (a⁻¹) ^ α.degree * partialDerivVec ℂ α g (fun i ↦ u i / a) := by
  have h := partialDerivVec_comp_sub_div isOpen_univ hg.differentiableOn (0 : Fin d → ℂ)
    (neg_ne_zero.mpr ha) α (mem_univ (fun i ↦ ((0 : Fin d → ℂ) i - u i) / (-a)))
  have hfun : (fun w : Fin d → ℂ ↦ g (fun i ↦ ((0 : Fin d → ℂ) i - w i) / (-a))) =
      fun w ↦ g (fun i ↦ w i / a) := by
    ext w; congr 1; ext i; rw [Pi.zero_apply, zero_sub, neg_div_neg_eq]
  have hpt : (fun i : Fin d ↦ ((0 : Fin d → ℂ) i - u i) / (-a)) = fun i ↦ u i / a := by
    ext i; rw [Pi.zero_apply, zero_sub, neg_div_neg_eq]
  rw [hfun, hpt, inv_neg, neg_neg] at h
  exact h

private def projParCLM {d n : ℕ} (hn : n ≤ d) : (Fin d → ℂ) →L[ℂ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj ⟨i.1, i.2.trans_le hn⟩

private def projPerpCLM {d n : ℕ} (hn : n ≤ d) : (Fin d → ℂ) →L[ℂ] (Fin (d - n) → ℂ) :=
  ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj ⟨n + j.1, by omega⟩

@[simp] private lemma projParCLM_apply {d n : ℕ} (hn : n ≤ d) (u : Fin d → ℂ) :
    projParCLM hn u = projPar hn u := by
  ext i; simp [projParCLM, projPar_def]

@[simp] private lemma projPerpCLM_apply {d n : ℕ} (hn : n ≤ d) (u : Fin d → ℂ) :
    projPerpCLM hn u = projPerp hn u := by
  ext j; simp [projPerpCLM, projPerp_def]

private lemma partialDerivVec_projPar_mul_projPerp {d n : ℕ} (hn : n ≤ d)
    {f₁ : (Fin n → ℂ) → ℂ} {f₂ : (Fin (d - n) → ℂ) → ℂ}
    (hf₁ : Differentiable ℂ f₁) (hf₂ : Differentiable ℂ f₂)
    (α : MultiIndex d) (u : Fin d → ℂ) :
    partialDerivVec ℂ α (fun w ↦ f₁ (projPar hn w) * f₂ (projPerp hn w)) u =
      partialDerivVec ℂ (projPar hn α) f₁ (projPar hn u) *
        partialDerivVec ℂ (projPerp hn α) f₂ (projPerp hn u) := by
  suffices ∀ (k : ℕ) (γ : MultiIndex d), γ.degree = k → ∀ w : Fin d → ℂ,
      partialDerivVec ℂ γ (fun y ↦ f₁ (projPar hn y) * f₂ (projPerp hn y)) w =
        partialDerivVec ℂ (projPar hn γ) f₁ (projPar hn w) *
          partialDerivVec ℂ (projPerp hn γ) f₂ (projPerp hn w) from
    this α.degree α rfl u
  intro k; induction k with
  | zero =>
    intro γ hγ w
    obtain rfl := MultiIndex.eq_zero_of_degree_eq_zero hγ
    have hp1 : projPar hn (0 : MultiIndex d) = 0 := by ext i; simp [projPar_def]
    have hp2 : projPerp hn (0 : MultiIndex d) = 0 := by ext j; simp [projPerp_def]
    rw [hp1, hp2, partialDerivVec_zero, partialDerivVec_zero, partialDerivVec_zero]
  | succ k ih =>
    intro γ hγ w
    rcases exists_pos_coord_of_degree_succ hγ with ⟨i, β, rfl, hβ⟩
    let F : (Fin d → ℂ) → ℂ := fun y ↦ f₁ (projPar hn y) * f₂ (projPerp hn y)
    have hF_diff : Differentiable ℂ F := fun y ↦ by
      have h1 : DifferentiableAt ℂ (fun z ↦ f₁ (projPar hn z)) y := by
        simpa only [Function.comp_def, projParCLM_apply] using
          hf₁.differentiableAt.comp y (projParCLM hn).differentiableAt
      have h2 : DifferentiableAt ℂ (fun z ↦ f₂ (projPerp hn z)) y := by
        simpa only [Function.comp_def, projPerpCLM_apply] using
          hf₂.differentiableAt.comp y (projPerpCLM hn).differentiableAt
      exact h1.mul h2
    have hF_cd : ContDiffAt ℂ (β.degree + 1 : ℕ) F w :=
      (hF_diff.differentiableOn.analyticAt_of_finiteDimensional
        (isOpen_univ.mem_nhds (mem_univ w))).contDiffAt
    rw [partialDerivVec_single_add i β hF_cd]
    let G₁ : (Fin n → ℂ) → ℂ := partialDerivVec ℂ (projPar hn β) f₁
    let G₂ : (Fin (d - n) → ℂ) → ℂ := partialDerivVec ℂ (projPerp hn β) f₂
    have hG₁_diff : Differentiable ℂ G₁ :=
      differentiableOn_univ.mp
        (differentiableOn_partialDerivVec isOpen_univ hf₁.differentiableOn (projPar hn β))
    have hG₂_diff : Differentiable ℂ G₂ :=
      differentiableOn_univ.mp
        (differentiableOn_partialDerivVec isOpen_univ hf₂.differentiableOn (projPerp hn β))
    have heq_fn : partialDerivVec ℂ β F =
        ((G₁ ∘ projParCLM hn) * (G₂ ∘ projPerpCLM hn)) := by
      ext y
      simpa only [Pi.mul_apply, Function.comp_apply, projParCLM_apply, projPerpCLM_apply] using
        ih β hβ y
    rw [heq_fn]
    have hprod_fd := (hG₁_diff.differentiableAt.hasFDerivAt.comp w (projParCLM hn).hasFDerivAt).mul
      (hG₂_diff.differentiableAt.hasFDerivAt.comp w (projPerpCLM hn).hasFDerivAt)
    rw [hprod_fd.fderiv]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      Function.comp_apply, smul_eq_mul]
    by_cases hi : i.1 < n
    · let i_par : Fin n := ⟨i.1, hi⟩
      have hP : projParCLM hn (Pi.single i 1) = Pi.single i_par 1 := by
        ext j; simp only [projParCLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]
        by_cases hj : j = i_par
        · subst hj
          have heq_idx : (⟨i_par.1, i_par.2.trans_le hn⟩ : Fin d) = i := Fin.ext rfl
          simp [heq_idx]
        · have hne_idx : (⟨j.1, j.2.trans_le hn⟩ : Fin d) ≠ i := fun h ↦ by
            have hv : (⟨j.1, j.2.trans_le hn⟩ : Fin d).1 = i.1 := congrArg Fin.val h
            exact hj (Fin.ext hv)
          simp [hne_idx, hj]
      have hQ : projPerpCLM hn (Pi.single i 1) = 0 := by
        ext j; simp only [projPerpCLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
          Pi.zero_apply]
        have hne : (⟨n + j.1, by omega⟩ : Fin d) ≠ i := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp at hv; omega
        simp [hne]
      have hp_add : projPar hn (Pi.single i 1 + β) = Pi.single i_par 1 + projPar hn β := by
        ext j; simp only [projPar_def, Pi.add_apply]
        congr 1
        by_cases hj : j = i_par
        · subst hj
          have heq_idx : (⟨i_par.1, i_par.2.trans_le hn⟩ : Fin d) = i := Fin.ext rfl
          simp [heq_idx]
        · have hne_idx : (⟨j.1, j.2.trans_le hn⟩ : Fin d) ≠ i := fun h ↦ by
            have hv : (⟨j.1, j.2.trans_le hn⟩ : Fin d).1 = i.1 := congrArg Fin.val h
            exact hj (Fin.ext hv)
          simp [hne_idx, hj]
      have hq_add : projPerp hn (Pi.single i 1 + β) = projPerp hn β := by
        ext j; simp only [projPerp_def, Pi.add_apply]
        have hne : (⟨n + j.1, by omega⟩ : Fin d) ≠ i := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp at hv; omega
        simp [hne]
      have hf₁_cd : ContDiffAt ℂ (MultiIndex.degree (projPar hn β) + 1 : ℕ) f₁ (projPar hn w) :=
        (hf₁.differentiableOn.analyticAt_of_finiteDimensional
          (isOpen_univ.mem_nhds (mem_univ _))).contDiffAt
      rw [hP, hQ, map_zero, mul_zero, zero_add, hp_add, hq_add]
      simp only [projParCLM_apply, projPerpCLM_apply]
      rw [partialDerivVec_single_add i_par (projPar hn β) hf₁_cd]
      dsimp [G₁, G₂]; ring
    · let j_perp : Fin (d - n) := ⟨i.1 - n, by omega⟩
      have hP : projParCLM hn (Pi.single i 1) = 0 := by
        ext j; simp only [projParCLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
          Pi.zero_apply]
        have hne : (⟨j.1, j.2.trans_le hn⟩ : Fin d) ≠ i := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp at hv; omega
        simp [hne]
      have hQ : projPerpCLM hn (Pi.single i 1) = Pi.single j_perp 1 := by
        ext j; simp only [projPerpCLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]
        by_cases hj : j = j_perp
        · subst hj
          have heq_idx : (⟨n + j_perp.1, by omega⟩ : Fin d) = i := by
            ext; dsimp [j_perp]; omega
          simp [heq_idx]
        · have hne_idx : (⟨n + j.1, by omega⟩ : Fin d) ≠ i := fun h ↦
            hj (Fin.ext (by have hv := congrArg Fin.val h; dsimp [j_perp] at hv ⊢; omega))
          simp [hne_idx, hj]
      have hp_add : projPar hn (Pi.single i 1 + β) = projPar hn β := by
        ext j; simp only [projPar_def, Pi.add_apply]
        have hne : (⟨j.1, j.2.trans_le hn⟩ : Fin d) ≠ i := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp at hv; omega
        simp [hne]
      have hq_add : projPerp hn (Pi.single i 1 + β) = Pi.single j_perp 1 + projPerp hn β := by
        ext j; simp only [projPerp_def, Pi.add_apply]
        congr 1
        by_cases hj : j = j_perp
        · subst hj
          have heq_idx : (⟨n + j_perp.1, by omega⟩ : Fin d) = i := by
            ext; dsimp [j_perp]; omega
          simp [heq_idx]
        · have hne_idx : (⟨n + j.1, by omega⟩ : Fin d) ≠ i := fun h ↦
            hj (Fin.ext (by have hv := congrArg Fin.val h; dsimp [j_perp] at hv ⊢; omega))
          simp [hne_idx, hj]
      have hf₂_cd : ContDiffAt ℂ (MultiIndex.degree (projPerp hn β) + 1 : ℕ) f₂ (projPerp hn w) :=
        (hf₂.differentiableOn.analyticAt_of_finiteDimensional
          (isOpen_univ.mem_nhds (mem_univ _))).contDiffAt
      rw [hP, hQ, map_zero, mul_zero, add_zero, hp_add, hq_add]
      simp only [projParCLM_apply, projPerpCLM_apply]
      rw [partialDerivVec_single_add j_perp (projPerp hn β) hf₂_cd]

private lemma partialDerivVec_cexp_linear {n : ℕ} (k : Fin n → ℝ) (β : MultiIndex n)
    (w : Fin n → ℂ) :
    partialDerivVec ℂ β
        (fun v : Fin n → ℂ ↦
          Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin n, (k i : ℂ) * v i)) w =
      (∏ i : Fin n, (-2 * Real.pi * Complex.I * (k i : ℂ)) ^ (β i)) *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin n, (k i : ℂ) * w i) := by
  let L : (Fin n → ℂ) →L[ℂ] ℂ :=
    ∑ i : Fin n, (-2 * Real.pi * Complex.I * (k i : ℂ)) • ContinuousLinearMap.proj i
  have hL_apply : ∀ v : Fin n → ℂ,
      L v = -2 * Real.pi * Complex.I * ∑ i : Fin n, (k i : ℂ) * v i := fun v ↦ by
    simp only [L, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  suffices ∀ (m : ℕ) (γ : MultiIndex n), γ.degree = m → ∀ y : Fin n → ℂ,
      partialDerivVec ℂ γ (fun v ↦ Complex.exp (L v)) y =
        (∏ i : Fin n, (-2 * Real.pi * Complex.I * (k i : ℂ)) ^ (γ i)) * Complex.exp (L y) by
    simpa only [hL_apply] using this β.degree β rfl w
  intro m; induction m with
  | zero =>
    intro γ hγ y
    obtain rfl := MultiIndex.eq_zero_of_degree_eq_zero hγ
    simp [partialDerivVec_zero]
  | succ m ih =>
    intro γ hγ y
    rcases exists_pos_coord_of_degree_succ hγ with ⟨i, δ, rfl, hδ⟩
    have hexp_diff : Differentiable ℂ (fun v : Fin n → ℂ ↦ Complex.exp (L v)) :=
      L.differentiable.cexp
    have hexp_cd : ContDiffAt ℂ (δ.degree + 1 : ℕ) (fun v ↦ Complex.exp (L v)) y :=
      (hexp_diff.differentiableOn.analyticAt_of_finiteDimensional
        (isOpen_univ.mem_nhds (mem_univ y))).contDiffAt
    rw [partialDerivVec_single_add i δ hexp_cd]
    have heq_fn : partialDerivVec ℂ δ (fun v ↦ Complex.exp (L v)) =
        fun v ↦ (∏ j : Fin n, (-2 * Real.pi * Complex.I * (k j : ℂ)) ^ (δ j)) *
          Complex.exp (L v) := by
      ext v; exact ih δ hδ v
    rw [heq_fn]
    have hfd := (L.hasFDerivAt (x := y)).cexp.const_mul
      (∏ j : Fin n, (-2 * Real.pi * Complex.I * (k j : ℂ)) ^ (δ j))
    rw [hfd.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hLi : L (Pi.single i 1) = -2 * Real.pi * Complex.I * (k i : ℂ) := by
      rw [hL_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro hi_abs; exact absurd (Finset.mem_univ i) hi_abs
    have hprod : (∏ j : Fin n,
        (-2 * Real.pi * Complex.I * (k j : ℂ)) ^
          ((Pi.single (M := fun _ : Fin n ↦ ℕ) i 1 + δ) j)) =
        (-2 * Real.pi * Complex.I * (k i : ℂ)) *
          ∏ j : Fin n, (-2 * Real.pi * Complex.I * (k j : ℂ)) ^ (δ j) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ
          (fun j : Fin n ↦ (-2 * Real.pi * Complex.I * (k j : ℂ)) ^ (δ j)) (Finset.mem_univ i)]
      simp only [Pi.add_apply, Pi.single_eq_same, pow_add, pow_one]
      have hrest : (∏ x ∈ Finset.univ.erase i,
          (-2 * Real.pi * Complex.I * (k x : ℂ)) ^
            ((Pi.single (M := fun _ : Fin n ↦ ℕ) i 1) x) *
            (-2 * Real.pi * Complex.I * (k x : ℂ)) ^ (δ x)) =
          ∏ x ∈ Finset.univ.erase i, (-2 * Real.pi * Complex.I * (k x : ℂ)) ^ (δ x) :=
        Finset.prod_congr rfl fun j hj ↦ by
          rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj), pow_zero, one_mul]
      rw [hrest]; ring
    rw [hLi, hprod]; ring

/-- **Holomorphic Multi-Index Derivative Formula for `crandallZeta`** (Theorem 2.6 on
$D_{L_{\mathrm{far}}} \subseteq \mathbb{C}^d$, `thm:crandall`, `main.tex` lines 405–413). -/
theorem partialDerivVec_crandallZeta_eq {d n : ℕ} (hn : n ≤ d)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) (L_near : Finset (Fin d → ℝ))
    {lam : ℝ} (hlam : 0 < lam) {ν : ℂ} (hν : ∀ j : ℕ, ν + 2 * (j : ℂ) ≠ 0)
    (hν_dual : n = d ∨ ∀ j : ℕ, ν - (n : ℂ) + 2 * (j : ℂ) ≠ 0)
    (α : MultiIndex d) {u : Fin d → ℂ}
    (hu : u ∈ farConeDomain (bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ)))) :
    partialDerivVec ℂ α (crandallZeta hn A L_near lam ν) u =
      (((Real.pi / lam ^ 2 : ℝ) : ℂ) ^ (ν / 2) / Complex.Gamma (ν / 2)) *
        ((∑' z : ↑(bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ))),
            (-1 : ℂ) ^ α.degree * ((lam : ℂ) ^ α.degree)⁻¹ *
              partialDerivVec ℂ α (Complex.upperCrandall ν)
                (fun i ↦ ((z : Fin d → ℝ) i - u i) / (lam : ℂ))) -
          (∑ z ∈ L_near,
            (-1 : ℂ) ^ α.degree * ((lam : ℂ) ^ α.degree)⁻¹ *
              partialDerivVec ℂ α (Complex.lowerCrandall ν)
                (fun i ↦ (z i - u i) / (lam : ℂ))) +
          ((lam ^ n / bravaisVolume A : ℝ) : ℂ) *
            ∑' k : ↑(bravaisDualLattice A),
              (∏ i : Fin n,
                (-2 * Real.pi * Complex.I * ((k : Fin n → ℝ) i : ℂ)) ^ (projPar hn α i)) *
              Complex.exp (-2 * Real.pi * Complex.I *
                ∑ i : Fin n, ((k : Fin n → ℝ) i : ℂ) * projPar hn u i) *
              ((lam : ℂ) ^ MultiIndex.degree (projPerp hn α))⁻¹ *
              partialDerivVec ℂ (projPerp hn α)
                (Complex.incompleteBessel ((n : ℂ) - ν)
                  (WithLp.toLp 2 (lam • (k : Fin n → ℝ))))
                (fun j ↦ projPerp hn u j / (lam : ℂ))) := by
  set L_far := bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ))
  set U := farConeDomain L_far
  have hU_open : IsOpen U := isOpen_farConeDomain hn hA Set.sdiff_subset
  have hlam_c : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hpow_sign : ∀ m : ℕ, (-(lam : ℂ)⁻¹) ^ m = (-1 : ℂ) ^ m * ((lam : ℂ) ^ m)⁻¹ := fun m ↦ by
    rw [show (-(lam : ℂ)⁻¹) = (-1 : ℂ) * (lam : ℂ)⁻¹ by ring, mul_pow, inv_pow]
  -- 1. Far-field upper Crandall tsum:
  let f_far : ↑L_far → (Fin d → ℂ) → ℂ := fun z w ↦
    Complex.upperCrandall ν (fun i ↦ ((z : Fin d → ℝ) i - w i) / (lam : ℂ))
  have hf_far_diff : ∀ z : ↑L_far, DifferentiableOn ℂ (f_far z) U := fun z ↦
    (Complex.differentiableOn_upperCrandall ν).comp
      (differentiable_sub_div_const (ofRealPi z.1) (lam : ℂ)).differentiableOn
      fun w hw ↦ by
        change w ∈ farConeDomain L_far at hw
        rw [farConeDomain_def] at hw
        simpa [Pi.sub_apply] using Complex.inComplexCone_div_ofReal hlam (hw z.1 z.2)
  have hS_far_diff : DifferentiableOn ℂ (fun w ↦ ∑' z : ↑L_far, f_far z w) U :=
    Complex.differentiableOn_tsum_of_summable_norm_pi hU_open hf_far_diff
      fun u₀ hu₀ ↦ exists_local_bound_upperCrandall_far hn hA L_near hlam ν hu₀
  have h_deriv_far : partialDerivVec ℂ α (fun w ↦ ∑' z : ↑L_far, f_far z w) u =
      ∑' z : ↑L_far, (-1 : ℂ) ^ α.degree * ((lam : ℂ) ^ α.degree)⁻¹ *
        partialDerivVec ℂ α (Complex.upperCrandall ν)
          (fun i ↦ ((z : Fin d → ℝ) i - u i) / (lam : ℂ)) := by
    rcases exists_local_bound_upperCrandall_far hn hA L_near hlam ν hu with
      ⟨r, hr, M, hsub_r, hM, hb⟩
    have hts := Complex.hasSum_partialDerivVec_tsum hr
      (fun z ↦ (hf_far_diff z).mono (ball_subset_closedBall.trans hsub_r))
      hM (fun z w hw ↦ hb z w (ball_subset_closedBall hw)) α
    rw [← hts.tsum_eq]
    refine tsum_congr fun z ↦ ?_
    have hcone_z : (fun i ↦ (((z : Fin d → ℝ) i : ℂ) - u i) / (lam : ℂ)) ∈
        {v : Fin d → ℂ | Complex.inComplexCone v} := by
      have hu' : u ∈ farConeDomain L_far := hu
      rw [farConeDomain_def] at hu'
      simpa [Pi.sub_apply] using Complex.inComplexCone_div_ofReal hlam (hu' z.1 z.2)
    have hch := partialDerivVec_comp_sub_div Complex.isOpen_inComplexCone
      (Complex.differentiableOn_upperCrandall ν) (ofRealPi z.1) hlam_c α hcone_z
    simp only [f_far, ofRealPi_apply] at hch ⊢; rw [hch, hpow_sign]
  -- 2. Near-field finite lower Crandall sum:
  let f_near : (Fin d → ℝ) → (Fin d → ℂ) → ℂ := fun z w ↦
    Complex.lowerCrandall ν (fun i ↦ (z i - w i) / (lam : ℂ))
  have hf_near_diff : ∀ z : Fin d → ℝ, Differentiable ℂ (f_near z) := fun z ↦
    (Complex.differentiable_lowerCrandall hν).comp
      (differentiable_sub_div_const (ofRealPi z) (lam : ℂ))
  have hS_near_diff : DifferentiableOn ℂ (fun w ↦ ∑ z ∈ L_near, f_near z w) U :=
    (Differentiable.fun_sum fun z _ ↦ hf_near_diff z).differentiableOn
  have h_deriv_near : partialDerivVec ℂ α (fun w ↦ ∑ z ∈ L_near, f_near z w) u =
      ∑ z ∈ L_near, (-1 : ℂ) ^ α.degree * ((lam : ℂ) ^ α.degree)⁻¹ *
        partialDerivVec ℂ α (Complex.lowerCrandall ν)
          (fun i ↦ (z i - u i) / (lam : ℂ)) := by
    rw [partialDerivVec_finset_sum L_near hU_open
      (fun z _ ↦ (hf_near_diff z).differentiableOn) α hu]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hch := partialDerivVec_comp_sub_div isOpen_univ
      (Complex.differentiable_lowerCrandall hν).differentiableOn (ofRealPi z) hlam_c α (u := u)
      (mem_univ _)
    simp only [f_near, ofRealPi_apply] at hch ⊢; rw [hch, hpow_sign]
  -- 3. Reciprocal-space incomplete Bessel tsum:
  let f_dual : ↑(bravaisDualLattice A) → (Fin d → ℂ) → ℂ := fun k w ↦
    Complex.exp (-2 * Real.pi * Complex.I *
      ∑ i : Fin n, ((k : Fin n → ℝ) i : ℂ) * projPar hn w i) *
    Complex.incompleteBessel ((n : ℂ) - ν)
      (WithLp.toLp 2 (lam • (k : Fin n → ℝ)))
      (fun j ↦ projPerp hn w j / (lam : ℂ))
  have hf_dual_diff : ∀ k : ↑(bravaisDualLattice A), Differentiable ℂ (f_dual k) :=
    fun k ↦ differentiableOn_dual_summand hn hlam hν_dual k.1
  have hS_dual_entire : DifferentiableOn ℂ (fun w ↦ ∑' k : ↑(bravaisDualLattice A), f_dual k w)
      Set.univ := by
    refine Complex.differentiableOn_tsum_of_summable_norm_pi isOpen_univ
      (fun k ↦ (hf_dual_diff k).differentiableOn) fun u₀ _ ↦ ?_
    rcases exists_local_bound_incompleteBessel_dual hn hA hlam hν_dual u₀ with ⟨M, hM, hb⟩
    exact ⟨1, zero_lt_one, M, subset_univ _, hM, hb⟩
  have h_deriv_dual :
      partialDerivVec ℂ α (fun w ↦ ∑' k : ↑(bravaisDualLattice A), f_dual k w) u =
        ∑' k : ↑(bravaisDualLattice A),
          (∏ i : Fin n,
            (-2 * Real.pi * Complex.I * ((k : Fin n → ℝ) i : ℂ)) ^ (projPar hn α i)) *
          Complex.exp (-2 * Real.pi * Complex.I *
            ∑ i : Fin n, ((k : Fin n → ℝ) i : ℂ) * projPar hn u i) *
          ((lam : ℂ) ^ MultiIndex.degree (projPerp hn α))⁻¹ *
          partialDerivVec ℂ (projPerp hn α)
            (Complex.incompleteBessel ((n : ℂ) - ν)
              (WithLp.toLp 2 (lam • (k : Fin n → ℝ))))
            (fun j ↦ projPerp hn u j / (lam : ℂ)) := by
    rcases exists_local_bound_incompleteBessel_dual hn hA hlam hν_dual u with ⟨M, hM, hb⟩
    have hts := Complex.hasSum_partialDerivVec_tsum zero_lt_one
      (fun k ↦ (hf_dual_diff k).differentiableOn) hM
      (fun k w hw ↦ hb k w (ball_subset_closedBall hw)) α
    rw [← hts.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    have hf₁_diff : Differentiable ℂ (fun v : Fin n → ℂ ↦
        Complex.exp (-2 * Real.pi * Complex.I *
          ∑ i : Fin n, ((k : Fin n → ℝ) i : ℂ) * v i)) := by
      refine Differentiable.cexp (Differentiable.const_mul ?_ _)
      exact Differentiable.fun_sum fun i _ ↦ by
        have heq : (fun v : Fin n → ℂ ↦ ((k : Fin n → ℝ) i : ℂ) * v i) =
            fun v ↦ ((k : Fin n → ℝ) i : ℂ) • v i := rfl
        rw [heq]
        exact (differentiable_coord (d := n) i).const_smul (((k : Fin n → ℝ) i : ℂ))
    have hf₂_inner_diff : Differentiable ℂ
        (fun v : Fin (d - n) → ℂ ↦
          Complex.incompleteBessel ((n : ℂ) - ν)
            (WithLp.toLp 2 (lam • (k : Fin n → ℝ)))
            (fun j ↦ v j / (lam : ℂ))) := by
      have hdiv_v : Differentiable ℂ
          (fun v : Fin (d - n) → ℂ ↦ fun j : Fin (d - n) ↦ v j / (lam : ℂ)) :=
        differentiable_pi.mpr fun j ↦ by
          have heq : (fun v : Fin (d - n) → ℂ ↦ v j / (lam : ℂ)) =
              fun v ↦ (lam : ℂ)⁻¹ • v j := by
            ext v; simp [div_eq_mul_inv, mul_comm]
          rw [heq]
          exact (differentiable_coord (d := d - n) j).const_smul (lam : ℂ)⁻¹
      by_cases hk0 : (k : Fin n → ℝ) = 0
      · have hlam0 : WithLp.toLp 2 (lam • (k : Fin n → ℝ)) = 0 := by simp [hk0]
        simp_rw [hlam0, Complex.incompleteBessel_zero_left,
          show -((n : ℂ) - ν) = ν - (n : ℂ) by ring]
        rcases hν_dual with rfl | hpoles
        · have hconst : (fun v : Fin (n - n) → ℂ ↦
              Complex.lowerCrandall (ν - (n : ℂ)) (fun j ↦ v j / (lam : ℂ))) =
              fun _ ↦ Complex.lowerCrandall (ν - (n : ℂ)) (0 : Fin (n - n) → ℂ) := by
            ext v; congr 1; ext j; exact Fin.elim0 (Nat.sub_self n ▸ j)
          rw [hconst]; exact differentiable_const _
        · exact (Complex.differentiable_lowerCrandall hpoles).comp hdiv_v
      · have hlamk : WithLp.toLp 2 (lam • (k : Fin n → ℝ)) ≠ 0 := by
          intro h0
          exact hk0 ((smul_eq_zero.mp (congrArg WithLp.ofLp h0)).resolve_left hlam.ne')
        exact (Complex.differentiable_incompleteBessel (Or.inl hlamk)).comp hdiv_v
    have hsplit := partialDerivVec_projPar_mul_projPerp hn hf₁_diff hf₂_inner_diff α u
    have hpar_eq := partialDerivVec_cexp_linear k.1 (projPar hn α) (projPar hn u)
    have hperp_eq : partialDerivVec ℂ (projPerp hn α)
        (fun v : Fin (d - n) → ℂ ↦
          Complex.incompleteBessel ((n : ℂ) - ν)
            (WithLp.toLp 2 (lam • (k : Fin n → ℝ)))
            (fun j ↦ v j / (lam : ℂ))) (projPerp hn u) =
        ((lam : ℂ) ^ MultiIndex.degree (projPerp hn α))⁻¹ *
          partialDerivVec ℂ (projPerp hn α)
            (Complex.incompleteBessel ((n : ℂ) - ν)
              (WithLp.toLp 2 (lam • (k : Fin n → ℝ))))
            (fun j ↦ projPerp hn u j / (lam : ℂ)) := by
      by_cases hk0 : (k : Fin n → ℝ) = 0
      · have hlam0 : WithLp.toLp 2 (lam • (k : Fin n → ℝ)) = 0 := by simp [hk0]
        have hib0_fun :
            (Complex.incompleteBessel ((n : ℂ) - ν) (0 : EuclideanSpace ℝ (Fin n)) :
              (Fin (d - n) → ℂ) → ℂ) =
              Complex.lowerCrandall (d := d - n) (ν - (n : ℂ)) := by
          ext v
          rw [Complex.incompleteBessel_zero_left, show -((n : ℂ) - ν) = ν - (n : ℂ) by ring]
        rw [hlam0, hib0_fun]
        rcases hν_dual with rfl | hpoles
        · have hp0 : projPerp hn α = 0 :=
            MultiIndex.eq_zero_of_degree_eq_zero (by simp [MultiIndex.degree_def])
          rw [hp0]
          simp [partialDerivVec_zero]
        · rw [partialDerivVec_comp_div (Complex.differentiable_lowerCrandall hpoles) hlam_c,
            inv_pow]
      · have hlamk : WithLp.toLp 2 (lam • (k : Fin n → ℝ)) ≠ 0 := by
          intro h0
          exact hk0 ((smul_eq_zero.mp (congrArg WithLp.ofLp h0)).resolve_left hlam.ne')
        rw [partialDerivVec_comp_div
          (Complex.differentiable_incompleteBessel (Or.inl hlamk)) hlam_c, inv_pow]
    dsimp only [f_dual] at hsplit ⊢
    rw [hsplit, hpar_eq, hperp_eq]; ring
  -- Assemble linear combination of the three pieces:
  let S_far : (Fin d → ℂ) → ℂ := fun w ↦ ∑' z : ↑L_far, f_far z w
  let S_near : (Fin d → ℂ) → ℂ := fun w ↦ ∑ z ∈ L_near, f_near z w
  let S_dual : (Fin d → ℂ) → ℂ := fun w ↦ ∑' k : ↑(bravaisDualLattice A), f_dual k w
  have hcd_far : ContDiffAt ℂ α.degree S_far u :=
    (hS_far_diff.analyticAt_of_finiteDimensional (hU_open.mem_nhds hu)).contDiffAt
  have hcd_near : ContDiffAt ℂ α.degree S_near u :=
    (hS_near_diff.analyticAt_of_finiteDimensional (hU_open.mem_nhds hu)).contDiffAt
  have hcd_dual : ContDiffAt ℂ α.degree S_dual u :=
    ((hS_dual_entire.mono (subset_univ U)).analyticAt_of_finiteDimensional
      (hU_open.mem_nhds hu)).contDiffAt
  let c_pref : ℂ := ((Real.pi / lam ^ 2 : ℝ) : ℂ) ^ (ν / 2) / Complex.Gamma (ν / 2)
  let c_vol : ℂ := ((lam ^ n / bravaisVolume A : ℝ) : ℂ)
  have hcd1 : ContDiffAt ℂ α.degree ((-1 : ℂ) • S_near) u := hcd_near.const_smul (-1 : ℂ)
  have hcd2 : ContDiffAt ℂ α.degree (S_far + (-1 : ℂ) • S_near) u := hcd_far.add hcd1
  have hcd3 : ContDiffAt ℂ α.degree (c_vol • S_dual) u := hcd_dual.const_smul c_vol
  have hcd4 : ContDiffAt ℂ α.degree ((S_far + (-1 : ℂ) • S_near) + c_vol • S_dual) u :=
    hcd2.add hcd3
  have hfun_eq : crandallZeta hn A L_near lam ν =
      c_pref • ((S_far + (-1 : ℂ) • S_near) + c_vol • S_dual) := by
    ext w
    simp [crandallZeta_def, L_far, c_pref, c_vol, S_far, S_near, S_dual, f_far, f_near, f_dual,
      sub_eq_add_neg]
  rw [hfun_eq, partialDerivVec_smul c_pref hcd4, partialDerivVec_add hcd2 hcd3,
    partialDerivVec_add hcd_far hcd1, partialDerivVec_smul (-1 : ℂ) hcd_near,
    partialDerivVec_smul c_vol hcd_dual]
  dsimp only [S_far, S_near, S_dual]
  rw [h_deriv_far, h_deriv_near, h_deriv_dual]
  simp [c_pref, c_vol, sub_eq_add_neg]

/-- **Theorem 2.6 (Crandall Representation of Set Zeta Derivatives)** (`thm:crandall`, `main.tex`
lines 401–413, repaired with the chain-rule sign $(-1)^{|\bm\alpha|}$): for $\mathrm{Re}(\nu) >
n$, $\lambda > 0$, $\det A \neq 0$, $L_{\mathrm{near}} \subseteq L$ finite, $\bm\alpha \in
\mathbb{N}^d$, and $\bm r \notin L_{\mathrm{far}} = L \setminus L_{\mathrm{near}}$, the real
multi-index derivative $\partial^{\bm\alpha} Z_{L_{\mathrm{far}}, \nu}(\bm r)$ equals the
superexponentially convergent Crandall representation. -/
theorem partialDerivVec_setZeta_eq_crandall {d n : ℕ} (hn_pos : 0 < n) (hn : n ≤ d)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) {L_near : Finset (Fin d → ℝ)}
    (hnear : (L_near : Set (Fin d → ℝ)) ⊆ bravaisLattice (d := d) A)
    {lam : ℝ} (hlam : 0 < lam) {ν : ℂ} (hν : (n : ℝ) < ν.re) (α : MultiIndex d)
    {r : Fin d → ℝ} (hr : r ∉ bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ))) :
    partialDerivVec ℝ α (setZeta (bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ))) ν) r =
      (((Real.pi / lam ^ 2 : ℝ) : ℂ) ^ (ν / 2) / Complex.Gamma (ν / 2)) *
        ((∑' z : ↑(bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ))),
            (-1 : ℂ) ^ α.degree * ((lam : ℂ) ^ α.degree)⁻¹ *
              partialDerivVec ℂ α (Complex.upperCrandall ν)
                (fun i ↦ ((z : Fin d → ℝ) i - r i) / (lam : ℂ))) -
          (∑ z ∈ L_near,
            (-1 : ℂ) ^ α.degree * ((lam : ℂ) ^ α.degree)⁻¹ *
              partialDerivVec ℂ α (Complex.lowerCrandall ν)
                (fun i ↦ (z i - r i) / (lam : ℂ))) +
          ((lam ^ n / bravaisVolume A : ℝ) : ℂ) *
            ∑' k : ↑(bravaisDualLattice A),
              (∏ i : Fin n,
                (-2 * Real.pi * Complex.I * ((k : Fin n → ℝ) i : ℂ)) ^ (projPar hn α i)) *
              Complex.exp (-2 * Real.pi * Complex.I *
                ∑ i : Fin n, ((k : Fin n → ℝ) i : ℂ) * ((projPar hn r i : ℝ) : ℂ)) *
              ((lam : ℂ) ^ MultiIndex.degree (projPerp hn α))⁻¹ *
              partialDerivVec ℂ (projPerp hn α)
                (Complex.incompleteBessel ((n : ℂ) - ν)
                  (WithLp.toLp 2 (lam • (k : Fin n → ℝ))))
                (fun j ↦ ((projPerp hn r j : ℝ) : ℂ) / (lam : ℂ))) := by
  set L_far := bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ))
  have hν_pos : 0 < ν.re := (Nat.cast_pos.mpr hn_pos).trans hν
  have hpoles1 : ∀ j : ℕ, ν + 2 * (j : ℂ) ≠ 0 := fun j hj ↦ by
    have hre := congrArg Complex.re hj
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, Complex.zero_re] at hre
    linarith
  have hpoles2 : n = d ∨ ∀ j : ℕ, ν - (n : ℂ) + 2 * (j : ℂ) ≠ 0 := by
    right; intro j hj
    have hre := congrArg Complex.re hj
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, Complex.zero_re] at hre
    linarith
  have hU_open : IsOpen (farConeDomain L_far) := isOpen_farConeDomain hn hA Set.sdiff_subset
  have hr_cone : ofRealPi r ∈ farConeDomain L_far := ofRealPi_mem_farConeDomain hr
  have hF_df : DifferentiableOn ℂ (crandallZeta hn A L_near lam ν) (farConeDomain L_far) :=
    differentiableOn_crandallZeta hn hA L_near hlam hpoles1 hpoles2
  have hF_an : AnalyticAt ℂ (crandallZeta hn A L_near lam ν) (ofRealPi r) :=
    hF_df.analyticAt_of_finiteDimensional (hU_open.mem_nhds hr_cone)
  have hpre_open : IsOpen (ofRealPi ⁻¹' farConeDomain L_far) :=
    hU_open.preimage (continuous_ofRealPi d)
  have hcplx_id : ∀ z : ℂ, cplxEmbed ℂ z = z := fun z ↦ by
    apply Complex.ext <;> simp [cplxEmbed_apply]
  have hev : ∀ᶠ y in 𝓝 r,
      crandallZeta hn A L_near lam ν (ofRealPi y) = cplxEmbed ℂ (setZeta L_far ν y) := by
    filter_upwards [hpre_open.mem_nhds hr_cone] with y hy
    have hy_not : y ∉ L_far := fun hyL ↦ by
      change ofRealPi y ∈ farConeDomain L_far at hy
      rw [farConeDomain_def] at hy
      have hc := hy y hyL
      rw [show ofRealPi y - ofRealPi y = 0 by simp] at hc
      exact Complex.not_inComplexCone_zero hc
    rw [hcplx_id]
    exact crandallZeta_ofRealPi_eq_setZeta hn_pos hn hA hnear hlam hν hy_not
  have hbridge := partialDerivVec_eq_ofReal (𝕜 := ℂ) hF_an hev α
  rw [hcplx_id] at hbridge
  rw [← hbridge, partialDerivVec_crandallZeta_eq hn hA L_near hlam hpoles1 hpoles2 α hr_cone]
  simp only [L_far, projPar_def, projPerp_def, ofRealPi_apply]

end Papers.arxiv_2509_26274
