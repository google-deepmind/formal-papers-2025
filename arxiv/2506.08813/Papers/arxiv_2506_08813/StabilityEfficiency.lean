module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Schäfers, Jacob Finkenrath, Michael
   Günther, Francesco Knechtli, "Numerical stability of force-gradient integrators and their
   Hessian-free variants in lattice QCD simulations", arXiv:2506.08813 (v2),
   https://arxiv.org/abs/2506.08813v2, DOI: https://doi.org/10.1016/j.cpc.2026.110034. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08813.EfficiencyMeasures
public import Papers.arxiv_2506_08813.StabilityThreshold
public import PaperLib.NumericalAnalysis.TimeIntegration.LinearStabilityThreshold.RootMultiplicity
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Relative Stability Threshold, Chebyshev Bound, and Fourth-Order Families

Under standard Lean axioms, this module formalizes the relative stability threshold and its
universal Chebyshev upper bound $\mathrm{Eff}_{\mathtt{stab}} \le 2$ (Sections 4.2 and 4.3.1),
the relative stability threshold of `BACAB`/`BADAB` (Section 5.3), and the one- and two-parameter
fourth-order force-gradient and Hessian-free families `ABACABA`/`ABADABA` and
`BACABACAB`/`BADABADAB` together with their minimum-error and maximum-stability parameter constants
(Section 4.2, Section 5.3, and Appendix B) from Schäfers, Finkenrath, Günther, and Knechtli,
*Numerical stability of force-gradient integrators and their Hessian-free variants in lattice QCD
simulations* (`arXiv:2506.08813v2`), building on `Papers.arxiv_2506_08813.EfficiencyMeasures` and
`Papers.arxiv_2506_08813.StabilityThreshold`.

## Main declarations

- `maxStableStepSize`, `equalCostStepSize`, `effStab`,
  `maxStableStepSize_lt_equalCostStepSize_iff`, `derivative_eval_one_le_sq_of_abs_le_one`,
  `oscPolyStabilityBound_le_two_mul_of_natDegree_le`,
  `oscStabilityThreshold_le_oscPolyStabilityBound_of_consistent`,
  `oscStabilityThreshold_le_two_mul_of_natDegree_le`, `effStab_oscStabilityThreshold_le_two`,
  `effStab_oscStabilityThreshold_splitting_le_two`, `effStab_splittingMethod_le_two`,
  `badab_effStab_eq`.
- `oscStabilityPoly_sub_quartic_isBigO`, `abacabaA1`, `abacabaC2`, `abacabaStages`,
  `coeff_four_oscStabilityPoly_abacabaStages`, `oscStabilityPoly_abacabaStages_sub_quartic_isBigO`,
  `stageAlpha_stageBeta_abacabaStages_eq_zero`, `abacabaStages_false_one_sixth_eq`,
  `forceGradientIntegrator_abacabaStages_one_sixth_eq_bacabStages`,
  `hessianFreeIntegrator_abacabaStages_one_sixth_eq_bacabStages`,
  `abacabaStages_one_half_middle_singular`, `abadabaMaxStabB1`, `abadabaMinErrB1`,
  `abadaba_special_params_valid`, `bacabacabB1`, `bacabacabC2`, `bacabacabStages`,
  `coeff_four_oscStabilityPoly_bacabacabStages`,
  `oscStabilityPoly_bacabacabStages_sub_quartic_isBigO`,
  `stageAlpha_stageBeta_bacabacabStages_eq_zero`, `badabadabMinErrA2`, `badabadabMinErrB2`,
  `badabadab_minErr_valid`.

## Source correspondence

- `detection.tex` (`arXiv:2506.08813v2`, Section 4):
  - Lines 52–77 & 230, Eq. (24): `maxStableStepSize`, `equalCostStepSize`,
    `effStab`, `maxStableStepSize_lt_equalCostStepSize_iff`,
    `derivative_eval_one_le_sq_of_abs_le_one`, `oscStabilityThreshold_le_two_mul_of_natDegree_le`,
    `effStab_oscStabilityThreshold_le_two`, `effStab_splittingMethod_le_two`.
  - Lines 82–161, Eqs. (25a)–(26c): `abacabaStages`,
    `coeff_four_oscStabilityPoly_abacabaStages`, `abacabaStages_one_half_middle_singular`,
    `bacabacabStages`, `coeff_four_oscStabilityPoly_bacabacabStages`.
  - Line 340, Table 2: `badab_effStab_eq`.
- `numerical_tests.tex` (`arXiv:2506.08813v2`, Section 5.3,
  Eq. (35) and Table 5):
  `abadabaMaxStabB1`.
- `Appendix.tex` (`arXiv:2506.08813v2`, Appendix B.3, lines
  250–261): `abadabaMinErrB1`, `badabadabMinErrA2`, `badabadabMinErrB2`.

## Formalization Notes

None.
-/

public section

open scoped Topology Matrix

namespace Papers.arxiv_2506_08813

open NumericalAnalysis

/-! ### 1. Relative Stability Threshold and Universal Chebyshev Bound -/

section RelativeStabilityAndUniversalBound

/-- Maximum permissible stable step size $h_{\max} = z_* / \omega$ at frequency $\omega > 0$. -/
@[expose] noncomputable def maxStableStepSize (zStar ω : ℝ) : ℝ := zStar / ω
theorem maxStableStepSize_def : maxStableStepSize = fun zStar ω : ℝ ↦ zStar / ω := rfl
@[simp, grind =] theorem maxStableStepSize_apply (zStar ω : ℝ) :
    maxStableStepSize zStar ω = zStar / ω := rfl

/-- Equal-cost step size $\tilde{h} = \frac{z_*^{\{1\}}}{\omega} \cdot
\frac{n_f^{\{2\}} + \xi n_g^{\{2\}}}{n_f^{\{1\}} + \xi n_g^{\{1\}}}$. -/
@[expose] noncomputable def equalCostStepSize (zStar1 ω : ℝ) (nf1 ng1 nf2 ng2 : ℕ) (ξ : ℝ) : ℝ :=
  (zStar1 / ω) * (((nf2 : ℝ) + ξ * (ng2 : ℝ)) / ((nf1 : ℝ) + ξ * (ng1 : ℝ)))
theorem equalCostStepSize_def :
    equalCostStepSize = fun (zStar1 ω : ℝ) (nf1 ng1 nf2 ng2 : ℕ) (ξ : ℝ) ↦
      (zStar1 / ω) * (((nf2 : ℝ) + ξ * (ng2 : ℝ)) / ((nf1 : ℝ) + ξ * (ng1 : ℝ))) := rfl
@[simp, grind =] theorem equalCostStepSize_apply (zStar1 ω : ℝ) (nf1 ng1 nf2 ng2 : ℕ) (ξ : ℝ) :
    equalCostStepSize zStar1 ω nf1 ng1 nf2 ng2 ξ =
      (zStar1 / ω) * (((nf2 : ℝ) + ξ * (ng2 : ℝ)) / ((nf1 : ℝ) + ξ * (ng1 : ℝ))) := rfl

/-- Relative stability threshold $\mathrm{Eff}_{\mathtt{stab}} = z_* / (n_f + \xi n_g)$. -/
@[expose] noncomputable def effStab (zStar : ℝ) (nf ng : ℕ) (ξ : ℝ) : ℝ :=
  zStar / ((nf : ℝ) + ξ * (ng : ℝ))
theorem effStab_def :
    effStab = fun (zStar : ℝ) (nf ng : ℕ) (ξ : ℝ) ↦ zStar / ((nf : ℝ) + ξ * (ng : ℝ)) := rfl
@[simp, grind =] theorem effStab_apply (zStar : ℝ) (nf ng : ℕ) (ξ : ℝ) :
    effStab zStar nf ng ξ = zStar / ((nf : ℝ) + ξ * (ng : ℝ)) := rfl

/-- Equivalence between instability of the equal-cost step size $h_{\max}^{\{2\}} < \tilde{h}$
and strict dominance in relative stability threshold
$\mathrm{Eff}_{\mathtt{stab}}^{\{2\}} < \mathrm{Eff}_{\mathtt{stab}}^{\{1\}}$. -/
theorem maxStableStepSize_lt_equalCostStepSize_iff {zStar1 zStar2 ω ξ : ℝ} {nf1 ng1 nf2 ng2 : ℕ}
    (hω : 0 < ω) (hc1 : 0 < (nf1 : ℝ) + ξ * (ng1 : ℝ))
    (hc2 : 0 < (nf2 : ℝ) + ξ * (ng2 : ℝ)) :
    maxStableStepSize zStar2 ω < equalCostStepSize zStar1 ω nf1 ng1 nf2 ng2 ξ ↔
      effStab zStar2 nf2 ng2 ξ < effStab zStar1 nf1 ng1 ξ := by
  rw [maxStableStepSize_apply, equalCostStepSize_apply, effStab_apply, effStab_apply]
  set c1 : ℝ := (nf1 : ℝ) + ξ * (ng1 : ℝ); set c2 : ℝ := (nf2 : ℝ) + ξ * (ng2 : ℝ)
  rw [show (zStar1 / ω) * (c2 / c1) = (zStar1 * (c2 / c1)) / ω by ring,
    div_lt_div_iff_of_pos_right hω, div_lt_div_iff₀ hc2 hc1]
  exact ⟨fun h ↦ by
      have hm := mul_lt_mul_of_pos_right h hc1
      rwa [mul_assoc, div_mul_cancel₀ c2 hc1.ne'] at hm,
    fun h ↦ by
      have hm := mul_lt_mul_of_pos_right h (inv_pos.mpr hc1)
      rwa [mul_assoc, mul_inv_cancel₀ hc1.ne', mul_one, ← div_eq_mul_inv, mul_div_assoc] at hm⟩

/-- Markov–Chebyshev endpoint derivative inequality: any real polynomial $Q$ of degree at most $m$
satisfying $|Q(x)| \le 1$ on $[-1, 1]$ obeys $Q'(1) \le m^2$. -/
theorem derivative_eval_one_le_sq_of_abs_le_one {Q : Polynomial ℝ} {m : ℕ}
    (hdeg : Q.natDegree ≤ m) (hbnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Q.eval x| ≤ 1) :
    (Polynomial.derivative Q).eval 1 ≤ (m : ℝ) ^ 2 := by
  simpa [Polynomial.Chebyshev.derivative_T_eval_one] using
    Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
      (n := m) (k := 1) (le_refl (1 : ℝ)) (Polynomial.degree_le_of_natDegree_le hdeg) hbnd

private lemma oscStabilityPoly_eval_neg_unconditional (stages : List ForceGradientStage) (z : ℝ) :
    (oscStabilityPoly stages).eval (-z) = (oscStabilityPoly stages).eval z := by
  rw [oscStabilityPoly_eval_eq_half_trace, oscStabilityPoly_eval_eq_half_trace,
    ← conj_oscStabilityMatrix_neg]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
    reflectSignMatrix_apply_zero_zero, reflectSignMatrix_apply_zero_one,
    reflectSignMatrix_apply_one_zero, reflectSignMatrix_apply_one_one]; ring

private lemma coeff_odd_eq_zero_of_eval_neg_eq {p : Polynomial ℝ}
    (heven : ∀ z : ℝ, p.eval (-z) = p.eval z) (k : ℕ) :
    p.coeff (2 * k + 1) = 0 := by
  have hcomp : p.comp (Polynomial.C (-1) * Polynomial.X) = p :=
    Polynomial.funext fun z ↦ by simpa [Polynomial.eval_comp] using heven z
  have hc : ∀ q : Polynomial ℝ,
      (q.comp (Polynomial.C (-1) * Polynomial.X)).coeff (2 * k + 1) = -q.coeff (2 * k + 1) :=
    fun q ↦ Polynomial.induction_on' q (fun r s hr hs ↦ by
      rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hr, hs]; ring)
      (fun n a ↦ by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc,
          ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
        split_ifs with h
        · subst h; rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one]; ring
        · ring)
  have h := hc p; rw [hcomp] at h; linarith

/-- Chebyshev–Markov bound $z^* \le 2 m$ on the polynomial stability bound `oscPolyStabilityBound`
for any consistent force-gradient stage list whose stability polynomial has degree $\le 2 m$. -/
theorem oscPolyStabilityBound_le_two_mul_of_natDegree_le {stages : List ForceGradientStage} {m : ℕ}
    (hcons : IsConsistentStages stages) (hdeg : (oscStabilityPoly stages).natDegree ≤ 2 * m) :
    oscPolyStabilityBound stages ≤ 2 * (m : ℝ) := by
  set p := oscStabilityPoly stages; set R := oscPolyStabilityBound stages
  have hR_pos : 0 < R := oscPolyStabilityBound_pos_of_consistent hcons
  obtain ⟨_, _, hp2, _, _⟩ := oscStabilityPoly_consistent_low_coeffs hcons
  let P : Polynomial ℝ := ∑ i ∈ Finset.range (m + 1), Polynomial.C (p.coeff (2 * i)) *
    Polynomial.X ^ i
  have hP_deg : P.natDegree ≤ m :=
    (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun i hi ↦
      (Polynomial.natDegree_C_mul_X_pow_le (p.coeff (2 * i)) i).trans
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  have coeff_sum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℝ) (n : ℕ),
      (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
    fun s f n ↦ map_sum (Polynomial.lcoeff ℝ n) f s
  have hP_eval : ∀ z : ℝ, P.eval (z ^ 2) = p.eval z := fun z ↦ by
    have hp_sum : p = ∑ i ∈ Finset.range (m + 1), Polynomial.C (p.coeff (2 * i)) *
        Polynomial.X ^ (2 * i) := by
      ext n; rw [coeff_sum]
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [show k + k = 2 * k by ring]
        by_cases hk : k ≤ m
        · rw [Finset.sum_eq_single k
            (fun j _ hj ↦ by
              rw [Polynomial.coeff_C_mul_X_pow]
              exact ite_eq_right_iff.mpr fun h ↦ absurd (by omega : j = k) hj)
            (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)]; simp
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          exact (Finset.sum_eq_zero fun j hj ↦ by
            have := Finset.mem_range.mp hj; rw [Polynomial.coeff_C_mul_X_pow]
            exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)).symm
      · rw [coeff_odd_eq_zero_of_eval_neg_eq (oscStabilityPoly_eval_neg_unconditional stages) k]
        exact (Finset.sum_eq_zero fun j _ ↦ by
          rw [Polynomial.coeff_C_mul_X_pow]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)).symm
    conv_rhs => rw [hp_sum]
    change (Polynomial.evalRingHom (z ^ 2)) P = (Polynomial.evalRingHom z) _
    simp only [P, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, ← pow_mul]
  have hP_deriv0 : (Polynomial.derivative P).eval 0 = -(1 / 2 : ℝ) := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, coeff_sum]
    rcases m with _ | m'
    · have hp_const : p = Polynomial.C (p.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hdeg)
      have h0 : p.coeff 2 = 0 := by rw [hp_const, Polynomial.coeff_C]; simp
      linarith [hp2]
    · rw [Finset.sum_eq_single 1
        (fun j _ hj ↦ by
          rw [Polynomial.coeff_C_mul_X_pow]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hj)
        (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)]
      rw [Polynomial.coeff_C_mul_X_pow]; simp only [↓reduceIte, Nat.cast_zero, zero_add, mul_one]
      exact hp2
  let L : Polynomial ℝ := Polynomial.C (R ^ 2 / 2) * (1 - Polynomial.X)
  have hL_deg : L.natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le (R ^ 2 / 2) (1 - Polynomial.X)).trans
      ((Polynomial.natDegree_sub_le _ _).trans (by simp))
  let Q : Polynomial ℝ := P.comp L
  have hQ_deg : Q.natDegree ≤ m := by
    calc Q.natDegree ≤ P.natDegree * L.natDegree := le_of_eq Polynomial.natDegree_comp
      _ ≤ m * 1 := Nat.mul_le_mul hP_deg hL_deg
      _ = m := Nat.mul_one m
  have hQ_bnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Q.eval x| ≤ 1 := fun x hx ↦ by
    let z : ℝ := R * Real.sqrt ((1 - x) / 2)
    have hz_nn : 0 ≤ (1 - x) / 2 := by linarith [hx.2]
    have hsqrt_le : Real.sqrt ((1 - x) / 2) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt (by linarith [hx.1] : (1 - x) / 2 ≤ 1)
    have hz_mem : z ∈ Set.Icc 0 R := ⟨by positivity, by dsimp [z]; nlinarith [hR_pos]⟩
    have hLz : L.eval x = z ^ 2 := by
      dsimp [L, z]; simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_C, Polynomial.eval_X, mul_pow, Real.sq_sqrt hz_nn]; ring
    rw [show Q.eval x = P.eval (L.eval x) from Polynomial.eval_comp, hLz, hP_eval z]
    exact abs_oscStabilityPoly_le_one_of_mem_Icc hcons hz_mem
  have hQ_deriv1 : (Polynomial.derivative Q).eval 1 = R ^ 2 / 4 := by
    have hL1 : L.eval 1 = 0 := by simp [L]
    have hLd : Polynomial.derivative L = Polynomial.C (-(R ^ 2 / 2)) := by ext n; simp [L]
    rw [show Q = P.comp L from rfl, Polynomial.derivative_comp, Polynomial.eval_mul,
      Polynomial.eval_comp, hL1, hP_deriv0, hLd, Polynomial.eval_C]; ring
  have hmarkov := derivative_eval_one_le_sq_of_abs_le_one hQ_deg hQ_bnd
  rw [hQ_deriv1] at hmarkov; nlinarith [hR_pos, Nat.cast_nonneg (α := ℝ) m]

/-- Unconditional inequality $z_* \le z^*$ for any consistent force-gradient stage list. -/
theorem oscStabilityThreshold_le_oscPolyStabilityBound_of_consistent
    {stages : List ForceGradientStage} (hcons : IsConsistentStages stages) :
    oscStabilityThreshold stages ≤ oscPolyStabilityBound stages := by
  obtain ⟨⟨hz_nn, hz_stab⟩, _⟩ := isGreatest_oscStabilityThreshold hcons
  refine le_oscPolyStabilityBound_of_forall_Icc hcons hz_nn ?_
  have hIco : ∀ z ∈ Set.Ico 0 (oscStabilityThreshold stages),
      |(oscStabilityPoly stages).eval z| ≤ 1 := fun z ⟨hz0, hz_lt⟩ ↦ by
    have hp := (isStableStabilityMatrix_iff).mp (hz_stab z ⟨by linarith, hz_lt⟩)
    have htr : (oscStabilityPoly stages).eval z =
        (oscStabilityMatrix stages z 0 0 + oscStabilityMatrix stages z 1 1) / 2 := by
      rw [oscStabilityPoly_eval_eq_half_trace]
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]; ring
    rw [htr]
    rcases (isPowerBoundedMatrix_iff_abs_lt_one_or (det_oscStabilityMatrix stages z)).mp hp
      with hlt | heq | heq
    · exact hlt.le
    · rw [heq]; norm_num
    · rw [heq]; norm_num
  intro z ⟨hz0, hz_le⟩
  rcases eq_or_lt_of_le hz_le with rfl | hz_lt
  · rcases eq_or_lt_of_le hz0 with h0 | hz_pos
    · rw [← h0, ← Polynomial.coeff_zero_eq_eval_zero, oscStabilityPoly_coeff_zero]; norm_num
    · have hlim : Filter.Tendsto (fun w ↦ |(oscStabilityPoly stages).eval w|)
          (𝓝[<] (oscStabilityThreshold stages))
          (𝓝 |(oscStabilityPoly stages).eval (oscStabilityThreshold stages)|) :=
        (oscStabilityPoly stages).continuous.abs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT hz_pos] with w hw; exact hIco w ⟨hw.1.le, hw.2⟩
  · exact hIco z ⟨hz0, hz_lt⟩

/-- Universal Chebyshev bound $z_* \le 2 m$ on the linear stability threshold of any consistent
force-gradient stage list with $\deg \mathfrak{p} \le 2 m$. -/
theorem oscStabilityThreshold_le_two_mul_of_natDegree_le {stages : List ForceGradientStage} {m : ℕ}
    (hcons : IsConsistentStages stages) (hdeg : (oscStabilityPoly stages).natDegree ≤ 2 * m) :
    oscStabilityThreshold stages ≤ 2 * (m : ℝ) :=
  (oscStabilityThreshold_le_oscPolyStabilityBound_of_consistent hcons).trans
    (oscPolyStabilityBound_le_two_mul_of_natDegree_le hcons hdeg)

/-- Universal upper bound $\mathrm{Eff}_{\mathtt{stab}} \le 2$ (`detection.tex`, line 230) for any
consistent decomposition algorithm whose stability polynomial has degree at most $2(n_f + n_g)$
in the physical cost regime $\xi \ge 1$ with positive step cost $n_f + \xi n_g > 0$. -/
theorem effStab_oscStabilityThreshold_le_two {stages : List ForceGradientStage} {nf ng : ℕ}
    {ξ : ℝ} (hcons : IsConsistentStages stages)
    (hdeg : (oscStabilityPoly stages).natDegree ≤ 2 * (nf + ng)) (hξ : 1 ≤ ξ)
    (hc : 0 < (nf : ℝ) + ξ * (ng : ℝ)) :
    effStab (oscStabilityThreshold stages) nf ng ξ ≤ 2 := by
  rw [effStab_apply, div_le_iff₀ hc]
  have hz := oscStabilityThreshold_le_two_mul_of_natDegree_le hcons hdeg
  push_cast at hz
  linarith [show (ng : ℝ) ≤ ξ * (ng : ℝ) by nlinarith [Nat.cast_nonneg (α := ℝ) ng]]

/-- Universal upper bound $\mathrm{Eff}_{\mathtt{stab}} \le 2$ for conventional splitting methods
($n_g = 0$) at arbitrary relative cost $\xi \in \mathbb{R}$ whenever $n_f \ge 1$ and
$\deg \mathfrak{p} \le 2 n_f$. -/
theorem effStab_oscStabilityThreshold_splitting_le_two {stages : List ForceGradientStage} {nf : ℕ}
    (hcons : IsConsistentStages stages) (hdeg : (oscStabilityPoly stages).natDegree ≤ 2 * nf)
    (hnf : 0 < nf) (ξ : ℝ) :
    effStab (oscStabilityThreshold stages) nf 0 ξ ≤ 2 := by
  rw [effStab_apply]; simp only [Nat.cast_zero, mul_zero, add_zero]
  exact (div_le_iff₀ (Nat.cast_pos.mpr hnf)).mpr
    (oscStabilityThreshold_le_two_mul_of_natDegree_le hcons hdeg)

private lemma natDegree_stabilityMatrixPoly_splitting_bounds (stages : List SplittingStage) :
    (stages = [] → oscStabilityMatrixPoly (stages.map SplittingStage.toFGStage) = 1) ∧
      (stages ≠ [] →
        (oscStabilityMatrixPoly (stages.map SplittingStage.toFGStage) 0 0).natDegree ≤
            2 * stages.length - 2 ∧
          (oscStabilityMatrixPoly (stages.map SplittingStage.toFGStage) 1 0).natDegree ≤
            2 * stages.length - 1 ∧
          (oscStabilityMatrixPoly (stages.map SplittingStage.toFGStage) 0 1).natDegree ≤
            2 * stages.length - 1 ∧
          (oscStabilityMatrixPoly (stages.map SplittingStage.toFGStage) 1 1).natDegree ≤
            2 * stages.length) := by
  induction stages using List.reverseRecOn with
  | nil => simp
  | append_singleton front st ih =>
    refine ⟨fun h ↦ by simp at h, fun _ ↦ ?_⟩
    rw [List.map_append, List.map_singleton, oscStabilityMatrixPoly_append,
      oscStabilityMatrixPoly_cons, oscStabilityMatrixPoly_nil, one_mul, List.length_append,
      List.length_singleton]
    have hS00 : stabilityStageMatPoly st.toFGStage.toTriple 0 0 = 1 :=
      stabilityStageMatPoly_apply_zero_zero _
    have hS01 : stabilityStageMatPoly st.toFGStage.toTriple 0 1 =
        Polynomial.C st.a * Polynomial.X := by
      simp [SplittingStage.toFGStage_def, ForceGradientStage.toTriple_def]
    have hS10 : stabilityStageMatPoly st.toFGStage.toTriple 1 0 =
        Polynomial.C (-st.b) * Polynomial.X := by
      simp [SplittingStage.toFGStage_def, ForceGradientStage.toTriple_def]
    have hS11 : stabilityStageMatPoly st.toFGStage.toTriple 1 1 =
        (Polynomial.C (-st.b) * Polynomial.X) * (Polynomial.C st.a * Polynomial.X) + 1 := by
      simp [SplittingStage.toFGStage_def, ForceGradientStage.toTriple_def,
        stabilityStageMatPoly_apply_one_one]
    have hd01 : (Polynomial.C st.a * Polynomial.X).natDegree ≤ 1 := by
      simpa using Polynomial.natDegree_C_mul_X_pow_le st.a 1
    have hd10 : (Polynomial.C (-st.b) * Polynomial.X).natDegree ≤ 1 := by
      simpa using Polynomial.natDegree_C_mul_X_pow_le (-st.b) 1
    have hd11 : ((Polynomial.C (-st.b) * Polynomial.X) *
        (Polynomial.C st.a * Polynomial.X) + 1).natDegree ≤ 2 :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le (Polynomial.natDegree_mul_le.trans (by omega)) (by simp))
    rcases eq_or_ne front [] with rfl | hne
    · simp only [List.map_nil, oscStabilityMatrixPoly_nil, mul_one, List.length_nil, zero_add,
        hS00, hS01, hS10, hS11, Polynomial.natDegree_one]
      exact ⟨le_rfl, hd10, hd01, hd11⟩
    · obtain ⟨hd_00, hd_10, hd_01, hd_11⟩ := ih.2 hne
      have hlen_pos : 1 ≤ front.length := List.length_pos_of_ne_nil hne
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hS00, hS01, hS10, hS11, one_mul]
      exact ⟨(Polynomial.natDegree_add_le _ _).trans
          (max_le (by omega) (Polynomial.natDegree_mul_le.trans (by omega))),
        (Polynomial.natDegree_add_le _ _).trans (max_le
          (Polynomial.natDegree_mul_le.trans (by omega))
          (Polynomial.natDegree_mul_le.trans (by omega))),
        (Polynomial.natDegree_add_le _ _).trans
          (max_le (by omega) (Polynomial.natDegree_mul_le.trans (by omega))),
        (Polynomial.natDegree_add_le _ _).trans (max_le
          (Polynomial.natDegree_mul_le.trans (by omega))
          (Polynomial.natDegree_mul_le.trans (by omega)))⟩

/-- Every $s$-stage conventional splitting method has stability polynomial degree $\le 2 s$, and
consequently satisfies $\mathrm{Eff}_{\mathtt{stab}} \le 2$ whenever consistent. -/
theorem effStab_splittingMethod_le_two {stages : List SplittingStage}
    (hcons : IsConsistentSplitting stages) (ξ : ℝ) :
    (oscStabilityPoly (stages.map SplittingStage.toFGStage)).natDegree ≤ 2 * stages.length ∧
      effStab (oscStabilityThreshold (stages.map SplittingStage.toFGStage))
        stages.length 0 ξ ≤ 2 := by
  have hcons_fg : IsConsistentStages (stages.map SplittingStage.toFGStage) :=
    (isConsistentSplitting_iff_isConsistentStages stages).mp hcons
  have hlen_pos : 0 < stages.length := by
    have := stages_length_pos_of_consistent hcons_fg; simp at this; omega
  obtain ⟨_, _, _, hd11⟩ :=
    (natDegree_stabilityMatrixPoly_splitting_bounds stages).2 (List.ne_nil_of_length_pos hlen_pos)
  have hdeg : (oscStabilityPoly (stages.map SplittingStage.toFGStage)).natDegree ≤
      2 * stages.length := by
    rw [oscStabilityPoly_def, stabilityPoly_def, ← oscStabilityMatrixPoly_def]
    exact (Polynomial.natDegree_smul_le _ _).trans
      ((Polynomial.natDegree_add_le _ _).trans (max_le (by omega) hd11))
  exact ⟨hdeg, effStab_oscStabilityThreshold_splitting_le_two hcons_fg hdeg hlen_pos ξ⟩

/-- Relative stability threshold $\mathrm{Eff}_{\mathtt{stab}} = \frac{2\sqrt{3}}{3}$ of
`BADAB`/`BACAB` ($n_f = 2$, $n_g = 1$, $\xi = 1$, $z_* = 2\sqrt{3}$). -/
theorem badab_effStab_eq :
    effStab (oscStabilityThreshold bacabStages) 2 1 1 = 2 * Real.sqrt 3 / 3 := by
  rw [oscStabilityThreshold_bacabStages, effStab_apply]; norm_num

end RelativeStabilityAndUniversalBound

/-! ### 2. Fourth-Order Families `ABACABA`/`ABADABA` and `BACABACAB`/`BADABADAB` -/

section FourthOrderFamilies

private lemma coeff_mul_zero (p q : Polynomial ℝ) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by simp [Polynomial.coeff_mul]
private lemma coeff_mul_one (p q : Polynomial ℝ) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide]; simp
private lemma coeff_mul_two (p q : Polynomial ℝ) :
    (p * q).coeff 2 =
      p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide]
  simp [add_assoc]
private lemma coeff_mul_three (p q : Polynomial ℝ) :
    (p * q).coeff 3 = p.coeff 0 * q.coeff 3 + p.coeff 1 * q.coeff 2 +
      p.coeff 2 * q.coeff 1 + p.coeff 3 * q.coeff 0 := by
  rw [Polynomial.coeff_mul,
    show Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} by decide]; simp [add_assoc]
private lemma coeff_mul_four (p q : Polynomial ℝ) :
    (p * q).coeff 4 = p.coeff 0 * q.coeff 4 + p.coeff 1 * q.coeff 3 +
      p.coeff 2 * q.coeff 2 + p.coeff 3 * q.coeff 1 + p.coeff 4 * q.coeff 0 := by
  rw [Polynomial.coeff_mul,
    show Finset.antidiagonal 4 = {(0, 4), (1, 3), (2, 2), (3, 1), (4, 0)} by decide]
  simp [add_assoc]

/-- Any consistent self-adjoint force-gradient stage list with fourth-order stability coefficient
$\mathfrak{p}_4 = 1/24$ satisfies
$\mathfrak{p}(z) - (1 - z^2/2 + z^4/24) = \mathcal{O}(z^6)$ as $z \to 0$. -/
theorem oscStabilityPoly_sub_quartic_isBigO {stages : List ForceGradientStage}
    (hcons : IsConsistentStages stages) (hsym : IsSelfAdjointStages stages)
    (hc4 : (oscStabilityPoly stages).coeff 4 = 1 / 24) :
    (fun z ↦ (oscStabilityPoly stages).eval z - (1 - z ^ 2 / 2 + z ^ 4 / 24)) =O[𝓝 0]
      (fun z ↦ z ^ 6) := by
  obtain ⟨hp0, hp1, hp2, _, _⟩ := oscStabilityPoly_consistent_low_coeffs hcons
  have hp3 : (oscStabilityPoly stages).coeff 3 = 0 := oscStabilityPoly_coeff_odd hsym 1
  have hp5 : (oscStabilityPoly stages).coeff 5 = 0 := oscStabilityPoly_coeff_odd hsym 2
  let q : Polynomial ℝ := oscStabilityPoly stages -
    (1 - (1 / 2 : ℝ) • Polynomial.X ^ 2 + (1 / 24 : ℝ) • Polynomial.X ^ 4)
  have hdvd : Polynomial.X ^ 6 ∣ q := by
    rw [Polynomial.X_pow_dvd_iff]; intro d hd
    simp only [q, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
      AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow, smul_eq_mul]
    interval_cases d <;> norm_num [hp0, hp1, hp2, hp3, hc4, hp5]
  rcases hdvd with ⟨r, hr⟩
  have hev : ∀ z : ℝ, (oscStabilityPoly stages).eval z - (1 - z ^ 2 / 2 + z ^ 4 / 24) =
      z ^ 6 * r.eval z := fun z ↦ by
    have h := congrArg (Polynomial.eval z) hr
    simp only [q, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_smul, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      smul_eq_mul] at h; linarith
  rw [Asymptotics.isBigO_iff]
  refine ⟨|r.eval 0| + 1, ?_⟩
  filter_upwards [(r.continuous.norm.tendsto 0).eventually
    (Iio_mem_nhds (show ‖r.eval 0‖ < |r.eval 0| + 1 by rw [Real.norm_eq_abs]; linarith))]
    with z hz
  rw [hev z, norm_mul, mul_comm, Real.norm_eq_abs (r.eval z)]
  exact mul_le_mul_of_nonneg_right hz.le (norm_nonneg _)

/-- Outer drift coefficient $a_1 = \frac{1}{2} \pm \frac{1}{\sqrt{24 b_1}}$ of `ABACABA`. -/
@[expose] noncomputable def abacabaA1 (sign : Bool) (b₁ : ℝ) : ℝ :=
  if sign then 1 / 2 + 1 / Real.sqrt (24 * b₁) else 1 / 2 - 1 / Real.sqrt (24 * b₁)
theorem abacabaA1_def : abacabaA1 = fun sign b₁ ↦
    if sign then 1 / 2 + 1 / Real.sqrt (24 * b₁) else 1 / 2 - 1 / Real.sqrt (24 * b₁) := rfl
@[simp, grind =] theorem abacabaA1_apply (sign : Bool) (b₁ : ℝ) : abacabaA1 sign b₁ =
    if sign then 1 / 2 + 1 / Real.sqrt (24 * b₁) else 1 / 2 - 1 / Real.sqrt (24 * b₁) := rfl

/-- Central force-gradient coefficient $c_2 = \frac{1}{12}(1 \pm \sqrt{6 b_1}(1 - b_1))$ of
`ABACABA`. -/
@[expose] noncomputable def abacabaC2 (sign : Bool) (b₁ : ℝ) : ℝ :=
  if sign then (1 / 12 : ℝ) * (1 + Real.sqrt (6 * b₁) * (1 - b₁))
  else (1 / 12 : ℝ) * (1 - Real.sqrt (6 * b₁) * (1 - b₁))
theorem abacabaC2_def : abacabaC2 = fun sign b₁ ↦
    if sign then (1 / 12 : ℝ) * (1 + Real.sqrt (6 * b₁) * (1 - b₁))
    else (1 / 12 : ℝ) * (1 - Real.sqrt (6 * b₁) * (1 - b₁)) := rfl
@[simp, grind =] theorem abacabaC2_apply (sign : Bool) (b₁ : ℝ) : abacabaC2 sign b₁ =
    if sign then (1 / 12 : ℝ) * (1 + Real.sqrt (6 * b₁) * (1 - b₁))
    else (1 / 12 : ℝ) * (1 - Real.sqrt (6 * b₁) * (1 - b₁)) := rfl

/-- Four-stage position-symmetric stage list of `ABACABA` / `ABADABA`. -/
@[expose] noncomputable def abacabaStages (sign : Bool) (b₁ : ℝ) : List ForceGradientStage :=
  let a₁ := abacabaA1 sign b₁; let c₂ := abacabaC2 sign b₁
  [⟨a₁, b₁, 0⟩, ⟨1 / 2 - a₁, 1 - 2 * b₁, c₂⟩, ⟨1 / 2 - a₁, b₁, 0⟩, ⟨a₁, 0, 0⟩]
theorem abacabaStages_def (sign : Bool) (b₁ : ℝ) : abacabaStages sign b₁ =
    [⟨abacabaA1 sign b₁, b₁, 0⟩, ⟨1 / 2 - abacabaA1 sign b₁, 1 - 2 * b₁, abacabaC2 sign b₁⟩,
     ⟨1 / 2 - abacabaA1 sign b₁, b₁, 0⟩, ⟨abacabaA1 sign b₁, 0, 0⟩] := rfl
@[simp, grind =] theorem abacabaStages_apply (sign : Bool) (b₁ : ℝ) : abacabaStages sign b₁ =
    [⟨abacabaA1 sign b₁, b₁, 0⟩, ⟨1 / 2 - abacabaA1 sign b₁, 1 - 2 * b₁, abacabaC2 sign b₁⟩,
     ⟨1 / 2 - abacabaA1 sign b₁, b₁, 0⟩, ⟨abacabaA1 sign b₁, 0, 0⟩] := rfl

/-- Position-symmetry of `abacabaStages` for all `sign` and `b₁`. -/
theorem abacabaStages_positionSymmetric (sign : Bool) (b₁ : ℝ) :
    IsPositionSymmetric (abacabaStages sign b₁) := by
  rw [isPositionSymmetric_iff_triples (by simp)]
  simp only [abacabaStages_apply, List.map_cons, List.map_nil, ForceGradientStage.toTriple_def]
  rw [show ∀ x₁ x₂ x₃ x₄ : ℝ × ℝ × ℝ, [x₁, x₂, x₃, x₄] = [x₁, x₂, x₃] ++ [x₄] from
    fun _ _ _ _ ↦ rfl, isPositionSymmetricTriples_append_singleton]; simp

/-- Self-adjointness of `abacabaStages` for all `sign` and `b₁`. -/
theorem abacabaStages_selfAdjoint (sign : Bool) (b₁ : ℝ) :
    IsSelfAdjointStages (abacabaStages sign b₁) :=
  (abacabaStages_positionSymmetric sign b₁).isSelfAdjointStages

/-- First-order consistency of `abacabaStages` for all `sign` and `b₁`. -/
theorem abacabaStages_consistent (sign : Bool) (b₁ : ℝ) :
    IsConsistentStages (abacabaStages sign b₁) := by
  rw [abacabaStages_def, isConsistentStages_iff]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  constructor <;> ring

/-- Fourth-order stability-polynomial coefficient $\mathfrak{p}_4 = 1/24$ for `abacabaStages`
whenever $b_1 > 0$. -/
theorem coeff_four_oscStabilityPoly_abacabaStages (sign : Bool) {b₁ : ℝ} (hb₁ : 0 < b₁) :
    (oscStabilityPoly (abacabaStages sign b₁)).coeff 4 = 1 / 24 := by
  set a₁ := abacabaA1 sign b₁; set c₂ := abacabaC2 sign b₁
  rw [← (oscStabilityMatrixPoly_diag_eq (abacabaStages_selfAdjoint sign b₁)).1]
  have hprod : oscStabilityMatrixPoly (abacabaStages sign b₁) =
      stabilityStageMatPoly (a₁, 0, 0) *
        (stabilityStageMatPoly (1 / 2 - a₁, b₁, 0) *
          (stabilityStageMatPoly (1 / 2 - a₁, 1 - 2 * b₁, c₂) *
            stabilityStageMatPoly (a₁, b₁, 0))) := by
    simp [a₁, c₂, ForceGradientStage.toTriple_def, mul_assoc]
  rw [hprod]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    stabilityStageMatPoly_apply_zero_zero, stabilityStageMatPoly_apply_zero_one,
    stabilityStageMatPoly_apply_one_zero, stabilityStageMatPoly_apply_one_one,
    Polynomial.coeff_add, coeff_mul_four, coeff_mul_three, coeff_mul_two, coeff_mul_one,
    coeff_mul_zero, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_one]; norm_num
  set t : ℝ := Real.sqrt (6 * b₁)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht_sq : t ^ 2 = 6 * b₁ := Real.sq_sqrt (by positivity)
  have hsqrt24 : Real.sqrt (24 * b₁) = 2 * t := by
    rw [show 24 * b₁ = 4 * (6 * b₁) by ring, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  cases sign
  · rw [show a₁ = 1 / 2 - 1 / (2 * t) by simp [a₁, abacabaA1_apply, hsqrt24],
      show c₂ = (1 / 12 : ℝ) * (1 - t * (1 - b₁)) by simp [c₂, abacabaC2_apply, t],
      show b₁ = t ^ 2 / 6 by linarith [ht_sq]]
    field_simp [ht_pos.ne']; ring
  · rw [show a₁ = 1 / 2 + 1 / (2 * t) by simp [a₁, abacabaA1_apply, hsqrt24],
      show c₂ = (1 / 12 : ℝ) * (1 + t * (1 - b₁)) by simp [c₂, abacabaC2_apply, t],
      show b₁ = t ^ 2 / 6 by linarith [ht_sq]]
    field_simp [ht_pos.ne']; ring

/-- Sixth-order harmonic-oscillator stability-polynomial asymptotics for `abacabaStages`. -/
theorem oscStabilityPoly_abacabaStages_sub_quartic_isBigO (sign : Bool) {b₁ : ℝ} (hb₁ : 0 < b₁) :
    (fun z ↦ (oscStabilityPoly (abacabaStages sign b₁)).eval z - (1 - z ^ 2 / 2 + z ^ 4 / 24))
      =O[𝓝 0] (fun z ↦ z ^ 6) :=
  oscStabilityPoly_sub_quartic_isBigO (abacabaStages_consistent sign b₁)
    (abacabaStages_selfAdjoint sign b₁) (coeff_four_oscStabilityPoly_abacabaStages sign hb₁)

/-- Exact vanishing of both third-order error coefficients `stageAlpha` and `stageBeta` for
`abacabaStages` whenever $b_1 > 0$. -/
theorem stageAlpha_stageBeta_abacabaStages_eq_zero (sign : Bool) {b₁ : ℝ} (hb₁ : 0 < b₁) :
    stageAlpha (abacabaStages sign b₁) = 0 ∧ stageBeta (abacabaStages sign b₁) = 0 := by
  set t : ℝ := Real.sqrt (6 * b₁)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht_sq : t ^ 2 = 6 * b₁ := Real.sq_sqrt (by positivity)
  have hsqrt24 : Real.sqrt (24 * b₁) = 2 * t := by
    rw [show 24 * b₁ = 4 * (6 * b₁) by ring, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [abacabaStages_apply, stageAlpha_apply, stageBeta_apply, bchCubicFold_def,
    List.foldl_cons, List.foldl_nil, bchCubicStep_apply]
  cases sign
  · simp only [abacabaA1_apply, abacabaC2_apply, Bool.false_eq_true, ↓reduceIte, hsqrt24]
    rw [show Real.sqrt (6 * b₁) = t from rfl, show b₁ = t ^ 2 / 6 by linarith [ht_sq]]
    constructor <;> { field_simp [ht_pos.ne']; ring }
  · simp only [abacabaA1_apply, abacabaC2_apply, ↓reduceIte, hsqrt24]
    rw [show Real.sqrt (6 * b₁) = t from rfl, show b₁ = t ^ 2 / 6 by linarith [ht_sq]]
    constructor <;> { field_simp [ht_pos.ne']; ring }

/-- At $b_1 = 1/6$ on the minus branch, `abacabaStages` equals `bacabStages ++ [⟨0, 0, 0⟩]`. -/
theorem abacabaStages_false_one_sixth_eq :
    abacabaStages false (1 / 6) = bacabStages ++ [⟨0, 0, 0⟩] := by
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have ha : abacabaA1 false (1 / 6) = 0 := by
    rw [abacabaA1_apply]
    simp only [Bool.false_eq_true, ↓reduceIte, show (24 : ℝ) * (1 / 6) = 4 by norm_num, hsqrt4]
    norm_num
  have hc : abacabaC2 false (1 / 6) = 1 / 72 := by
    rw [abacabaC2_apply]
    simp only [Bool.false_eq_true, ↓reduceIte, show (6 : ℝ) * (1 / 6) = 1 by norm_num,
      Real.sqrt_one]; norm_num
  rw [abacabaStages_def, bacabStages_def, ha, hc]; norm_num

/-- At $b_1 = 1/6$ on the minus branch, `ABACABA` reduces identically to `BACAB`. -/
theorem forceGradientIntegrator_abacabaStages_one_sixth_eq_bacabStages
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E →L[ℝ] E) (gradV : E → E) (h : ℝ) (z : E × E) :
    forceGradientIntegrator M gradV (abacabaStages false (1 / 6)) h z =
      forceGradientIntegrator M gradV bacabStages h z := by
  rw [abacabaStages_false_one_sixth_eq, forceGradientIntegrator_append]
  simp [forceGradientIntegrator_cons, forceGradientIntegrator_nil, zero_mul, positionUpdate_zero,
    forceGradientStep_c_zero, momentumUpdate_zero]

/-- At $b_1 = 1/6$ on the minus branch, `ABADABA` reduces identically to `BADAB`. -/
theorem hessianFreeIntegrator_abacabaStages_one_sixth_eq_bacabStages
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E →L[ℝ] E) (gradV : E → E) (h : ℝ) (z : E × E) :
    hessianFreeIntegrator M gradV (abacabaStages false (1 / 6)) h z =
      hessianFreeIntegrator M gradV bacabStages h z := by
  rw [abacabaStages_false_one_sixth_eq, hessianFreeIntegrator_append]
  simp [hessianFreeIntegrator_cons, hessianFreeIntegrator_nil, zero_mul, positionUpdate_zero,
    hessianFreeStep_c_zero, momentumUpdate_zero]

/-- At $b_1 = 1/2$, the central stage of `abacabaStages` has $b_2 = 0$ and $c_2 > 0$ on both sign
branches, so the Hessian-free denominator condition fails. -/
theorem abacabaStages_one_half_middle_singular (sign : Bool) :
    let st := (abacabaStages sign (1 / 2))[1]'(by simp)
    st.b = 0 ∧ 0 < st.c ∧ ¬ ∀ s ∈ abacabaStages sign (1 / 2), s.b ≠ 0 ∨ s.c = 0 := by
  dsimp only
  have hb : ((abacabaStages sign (1 / 2))[1]'(by simp)).b = 0 := by simp
  have hc : (0 : ℝ) < ((abacabaStages sign (1 / 2))[1]'(by simp)).c := by
    simp only [abacabaStages_apply, List.getElem_cons_succ, List.getElem_cons_zero, abacabaC2_apply]
    rw [show (6 : ℝ) * (1 / 2) = 3 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    cases sign
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hsq : (Real.sqrt 3 * (1 / 2)) ^ 2 < 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      linarith [show Real.sqrt 3 * (1 / 2) < 1 by nlinarith [Real.sqrt_nonneg 3]]
    · simp only [↓reduceIte]; linarith [Real.sqrt_nonneg 3]
  have hmem : (abacabaStages sign (1 / 2))[1]'(by simp) ∈ abacabaStages sign (1 / 2) :=
    List.getElem_mem _
  refine ⟨hb, hc, fun hall ↦ ?_⟩
  rcases hall _ hmem with hb_ne | hc_eq
  · exact hb_ne hb
  · exact hc.ne' hc_eq

/-- Maximum-stability parameter $b_1 = 0.050446855826563$ of `ABADABA` (Eq. (35)). -/
@[expose] noncomputable def abadabaMaxStabB1 : ℝ := 50446855826563 / 1000000000000000
theorem abadabaMaxStabB1_def : abadabaMaxStabB1 = 50446855826563 / 1000000000000000 := rfl
@[simp, grind =] theorem abadabaMaxStabB1_eq :
    abadabaMaxStabB1 = 50446855826563 / 1000000000000000 := rfl

/-- Minimum-error parameter $b_1 = 0.247597680043986$ of `ABADABA` (Eq. (B.6)). -/
@[expose] noncomputable def abadabaMinErrB1 : ℝ := 247597680043986 / 1000000000000000
theorem abadabaMinErrB1_def : abadabaMinErrB1 = 247597680043986 / 1000000000000000 := rfl
@[simp, grind =] theorem abadabaMinErrB1_eq :
    abadabaMinErrB1 = 247597680043986 / 1000000000000000 := rfl

/-- Both `abadabaMaxStabB1` and `abadabaMinErrB1` give non-singular Hessian-free stages and
fourth-order stability coefficient $\mathfrak{p}_4 = 1/24$ for `ABADABA`. -/
theorem abadaba_special_params_valid (sign : Bool) :
    (∀ s ∈ abacabaStages sign abadabaMaxStabB1, s.b ≠ 0 ∨ s.c = 0) ∧
      (∀ s ∈ abacabaStages sign abadabaMinErrB1, s.b ≠ 0 ∨ s.c = 0) ∧
      (oscStabilityPoly (abacabaStages sign abadabaMaxStabB1)).coeff 4 = 1 / 24 ∧
      (oscStabilityPoly (abacabaStages sign abadabaMinErrB1)).coeff 4 = 1 / 24 := by
  refine ⟨?_, ?_, coeff_four_oscStabilityPoly_abacabaStages sign (by norm_num),
    coeff_four_oscStabilityPoly_abacabaStages sign (by norm_num)⟩ <;>
  · intro s hs; simp only [abacabaStages_apply, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> [left; left; left; right] <;> norm_num

/-- Outer kick weight $b_1 = -4 b_2 a_2^2 + 4 b_2 a_2 - b_2 + \frac{1}{6}$ of `BACABACAB`. -/
@[expose] noncomputable def bacabacabB1 (a₂ b₂ : ℝ) : ℝ :=
  -4 * b₂ * a₂ ^ 2 + 4 * b₂ * a₂ - b₂ + 1 / 6
theorem bacabacabB1_def :
    bacabacabB1 = fun a₂ b₂ : ℝ ↦ -4 * b₂ * a₂ ^ 2 + 4 * b₂ * a₂ - b₂ + 1 / 6 := rfl
@[simp, grind =] theorem bacabacabB1_apply (a₂ b₂ : ℝ) :
    bacabacabB1 a₂ b₂ = -4 * b₂ * a₂ ^ 2 + 4 * b₂ * a₂ - b₂ + 1 / 6 := rfl

/-- Force-gradient weight $c_2$ of `BACABACAB` / `BADABADAB`. -/
@[expose] noncomputable def bacabacabC2 (a₂ b₂ : ℝ) : ℝ :=
  4 * a₂ ^ 4 * b₂ ^ 2 - 4 * a₂ ^ 3 * b₂ ^ 2 + 2 * a₂ ^ 2 * b₂ / 3 +
    a₂ * b₂ ^ 2 / 2 - a₂ * b₂ / 3 + 1 / 144
theorem bacabacabC2_def : bacabacabC2 = fun a₂ b₂ : ℝ ↦
    4 * a₂ ^ 4 * b₂ ^ 2 - 4 * a₂ ^ 3 * b₂ ^ 2 + 2 * a₂ ^ 2 * b₂ / 3 +
      a₂ * b₂ ^ 2 / 2 - a₂ * b₂ / 3 + 1 / 144 := rfl
@[simp, grind =] theorem bacabacabC2_apply (a₂ b₂ : ℝ) : bacabacabC2 a₂ b₂ =
    4 * a₂ ^ 4 * b₂ ^ 2 - 4 * a₂ ^ 3 * b₂ ^ 2 + 2 * a₂ ^ 2 * b₂ / 3 +
      a₂ * b₂ ^ 2 / 2 - a₂ * b₂ / 3 + 1 / 144 := rfl

/-- Five-stage velocity-symmetric stage list of `BACABACAB` / `BADABADAB`. -/
@[expose] noncomputable def bacabacabStages (a₂ b₂ : ℝ) : List ForceGradientStage :=
  let b₁ := bacabacabB1 a₂ b₂; let c₂ := bacabacabC2 a₂ b₂
  [⟨0, b₁, 0⟩, ⟨a₂, b₂, c₂⟩, ⟨1 / 2 - a₂, 1 - 2 * (b₁ + b₂), 0⟩, ⟨1 / 2 - a₂, b₂, c₂⟩,
   ⟨a₂, b₁, 0⟩]
theorem bacabacabStages_def (a₂ b₂ : ℝ) : bacabacabStages a₂ b₂ =
    [⟨0, bacabacabB1 a₂ b₂, 0⟩, ⟨a₂, b₂, bacabacabC2 a₂ b₂⟩,
     ⟨1 / 2 - a₂, 1 - 2 * (bacabacabB1 a₂ b₂ + b₂), 0⟩,
     ⟨1 / 2 - a₂, b₂, bacabacabC2 a₂ b₂⟩, ⟨a₂, bacabacabB1 a₂ b₂, 0⟩] := rfl
@[simp, grind =] theorem bacabacabStages_apply (a₂ b₂ : ℝ) : bacabacabStages a₂ b₂ =
    [⟨0, bacabacabB1 a₂ b₂, 0⟩, ⟨a₂, b₂, bacabacabC2 a₂ b₂⟩,
     ⟨1 / 2 - a₂, 1 - 2 * (bacabacabB1 a₂ b₂ + b₂), 0⟩,
     ⟨1 / 2 - a₂, b₂, bacabacabC2 a₂ b₂⟩, ⟨a₂, bacabacabB1 a₂ b₂, 0⟩] := rfl

/-- Velocity-symmetry of `bacabacabStages`. -/
theorem bacabacabStages_velocitySymmetric (a₂ b₂ : ℝ) :
    IsVelocitySymmetric (bacabacabStages a₂ b₂) := by
  rw [isVelocitySymmetric_iff_triples (by simp)]
  simp [ForceGradientStage.toTriple_def, isVelocitySymmetricTriples_cons]

/-- Self-adjointness of `bacabacabStages`. -/
theorem bacabacabStages_selfAdjoint (a₂ b₂ : ℝ) :
    IsSelfAdjointStages (bacabacabStages a₂ b₂) :=
  (bacabacabStages_velocitySymmetric a₂ b₂).isSelfAdjointStages

/-- First-order consistency of `bacabacabStages`. -/
theorem bacabacabStages_consistent (a₂ b₂ : ℝ) :
    IsConsistentStages (bacabacabStages a₂ b₂) := by
  rw [bacabacabStages_def, isConsistentStages_iff]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  constructor <;> ring

/-- Exact fourth-order stability-polynomial coefficient $\mathfrak{p}_4 = 1/24$ for
`bacabacabStages` for all $a_2, b_2 \in \mathbb{R}$. -/
theorem coeff_four_oscStabilityPoly_bacabacabStages (a₂ b₂ : ℝ) :
    (oscStabilityPoly (bacabacabStages a₂ b₂)).coeff 4 = 1 / 24 := by
  set b₁ := bacabacabB1 a₂ b₂; set c₂ := bacabacabC2 a₂ b₂
  set b₃ := 1 - 2 * (b₁ + b₂); set a₃ := 1 / 2 - a₂
  rw [← (oscStabilityMatrixPoly_diag_eq (bacabacabStages_selfAdjoint a₂ b₂)).1]
  have hprod : oscStabilityMatrixPoly (bacabacabStages a₂ b₂) =
      stabilityStageMatPoly (a₂, b₁, 0) *
        (stabilityStageMatPoly (a₃, b₂, c₂) *
          (stabilityStageMatPoly (a₃, b₃, 0) *
            (stabilityStageMatPoly (a₂, b₂, c₂) * stabilityStageMatPoly (0, b₁, 0)))) := by
    simp [b₁, c₂, b₃, a₃, ForceGradientStage.toTriple_def, mul_assoc]
  rw [hprod]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    stabilityStageMatPoly_apply_zero_zero, stabilityStageMatPoly_apply_zero_one,
    stabilityStageMatPoly_apply_one_zero, stabilityStageMatPoly_apply_one_one,
    Polynomial.coeff_add, coeff_mul_four, coeff_mul_three, coeff_mul_two, coeff_mul_one,
    coeff_mul_zero, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_one]; norm_num
  dsimp [b₁, c₂, b₃, a₃]; ring

/-- Sixth-order harmonic-oscillator stability-polynomial asymptotics for `bacabacabStages`. -/
theorem oscStabilityPoly_bacabacabStages_sub_quartic_isBigO (a₂ b₂ : ℝ) :
    (fun z ↦ (oscStabilityPoly (bacabacabStages a₂ b₂)).eval z - (1 - z ^ 2 / 2 + z ^ 4 / 24))
      =O[𝓝 0] (fun z ↦ z ^ 6) :=
  oscStabilityPoly_sub_quartic_isBigO (bacabacabStages_consistent a₂ b₂)
    (bacabacabStages_selfAdjoint a₂ b₂) (coeff_four_oscStabilityPoly_bacabacabStages a₂ b₂)

/-- Exact vanishing of both third-order error coefficients `stageAlpha` and `stageBeta` for
`bacabacabStages` for all $a_2, b_2 \in \mathbb{R}$. -/
theorem stageAlpha_stageBeta_bacabacabStages_eq_zero (a₂ b₂ : ℝ) :
    stageAlpha (bacabacabStages a₂ b₂) = 0 ∧ stageBeta (bacabacabStages a₂ b₂) = 0 := by
  simp only [bacabacabStages_apply, stageAlpha_apply, stageBeta_apply, bchCubicFold_def,
    List.foldl_cons, List.foldl_nil, bchCubicStep_apply, bacabacabB1_apply, bacabacabC2_apply]
  constructor <;> ring

/-- Minimum-error parameter $a_2 = 0.219039425103133$ of `BADABADAB` (Eq. (B.7)). -/
@[expose] noncomputable def badabadabMinErrA2 : ℝ := 219039425103133 / 1000000000000000
theorem badabadabMinErrA2_def : badabadabMinErrA2 = 219039425103133 / 1000000000000000 := rfl
@[simp, grind =] theorem badabadabMinErrA2_eq :
    badabadabMinErrA2 = 219039425103133 / 1000000000000000 := rfl

/-- Minimum-error parameter $b_2 = 0.311000565033563$ of `BADABADAB` (Eq. (B.7)). -/
@[expose] noncomputable def badabadabMinErrB2 : ℝ := 311000565033563 / 1000000000000000
theorem badabadabMinErrB2_def : badabadabMinErrB2 = 311000565033563 / 1000000000000000 := rfl
@[simp, grind =] theorem badabadabMinErrB2_eq :
    badabadabMinErrB2 = 311000565033563 / 1000000000000000 := rfl

/-- At the minimum-error parameter pair `(badabadabMinErrA2, badabadabMinErrB2)`, every stage of
`BADABADAB` satisfies the Hessian-free denominator nonvanishing condition $b_\ell \ne 0 \vee
c_\ell = 0$. -/
theorem badabadab_minErr_valid :
    ∀ s ∈ bacabacabStages badabadabMinErrA2 badabadabMinErrB2, s.b ≠ 0 ∨ s.c = 0 := by
  intro s hs; simp only [bacabacabStages_apply, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> [right; left; right; left; right] <;> norm_num

end FourthOrderFamilies

end Papers.arxiv_2506_08813
