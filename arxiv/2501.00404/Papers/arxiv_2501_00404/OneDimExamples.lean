module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Raphael Hauser, Yang Liu,
   Karl Welzel, Wenqi Zhu, "Efficient Implementation of Third-Order Tensor Methods with Adaptive
   Regularization for Unconstrained Optimization", arXiv:2501.00404 (v3),
   https://arxiv.org/abs/2501.00404, DOI: https://doi.org/10.1007/s12532-026-00313-6. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00404.OneDimPersistent

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Dimensional Bounded $0$-Persistent Curves, Reflection Symmetry, and Discontinuity Witness

Companion module to `OneDimPersistent` (`arXiv:2501.00404v3`), proving Corollary 4.8, the sign-flip
reduction for $t'(0) > 0$, and the explicit univariate fourth-degree polynomial example exhibiting
minimizer-curve discontinuity and transient minimizers under standard Lean axioms.

## Main declarations

- `exists_maximal_bounded_zeroPersistent_iff`, `exists_bounded_zeroPersistent_iff`: Corollary 4.8
  characterizing the existence of a bounded $0$-persistent minimizer curve via
  $t'(\bar{\alpha}) = 0$.
- `reflectPoly`, `isPersistentRegMinimizer_reflectPoly_iff`,
  `one_dimensional_persistent_minimizers_pos_deriv_empty`,
  `one_dimensional_persistent_minimizers_pos_deriv_nonempty`: reflection reduction for $t'(0) > 0$
  (Remark 4.10).
- `fig4Poly`, `fig4AlphaLeft`, `fig4AlphaRight`, `fig4_isLeast_oneDimRootSet`,
  `fig4_persistent_iff`, `fig4_transient_of_gt`, `fig4_transient_witness`,
  `fig4_not_exists_zeroPersistent`, `fig4_critical_sigma_values`: concrete $p = 3$ model
  $3x^4 - 10x^3 + 12x^2 - 5x$ (Figure 6 and Figure 7).

## Source correspondence

- `ARp.tex` (lines 663–681, 736–748, 834–898):
  Figure 6, Corollary 4.8, Remark 4.10, Figure 7.
- `appendix.tex` (lines 265–279):
  Appendix B.3 (Proof of Corollary 4.8).
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2501_00404

section BoundedZeroPersistent

/-- Assuming $\bar{\alpha}$ from the nonempty-root-set characterization exists (and satisfies the
simple-root condition), there exists a maximal, bounded, $0$-persistent minimizer curve of $t$ if
and only if $t'(\bar{\alpha}) = 0$. -/
theorem exists_maximal_bounded_zeroPersistent_iff {t : Polynomial ℝ} {p : ℕ} (hp : 1 ≤ p)
    (ht : t.natDegree ≤ p) (ht0 : t.derivative.eval 0 < 0) {αBar : ℝ}
    (hleast : IsLeast (oneDimRootSet t p) αBar)
    (hsimple :
      (t.derivative.eval αBar = 0 ∧ t.derivative.derivative.eval αBar ≠ 0) ∨
      ((oneDimSecondPoly t p).eval αBar = 0 ∧ (oneDimSecondPoly t p).derivative.eval αBar ≠ 0)) :
    (∃ γ : MinimizerCurve t.eval p, γ.IsMaximal ∧ γ.IsBounded ∧ γ.IsZeroPersistent) ↔
      t.derivative.eval αBar = 0 := by
  have hαBar_pos : 0 < αBar := (mem_oneDimRootSet_iff t p αBar |>.mp hleast.1).1
  have hno_root : ∀ α ∈ Set.Ioo 0 αBar, α ∉ oneDimRootSet t p :=
    fun α hα hmem ↦ not_le_of_gt hα.2 (hleast.2 hmem)
  have hmain := (one_dimensional_persistent_minimizers_nonempty hp ht ht0 hleast hsimple).1
  constructor
  · rintro ⟨γ, _, _, hzero⟩
    have hγ_pers : γ.IsPersistent := hzero.isPersistent
    rw [MinimizerCurve.isZeroPersistent_iff, MinimizerCurve.isCPersistent_iff] at hzero
    obtain ⟨hc₀_nonneg, _⟩ := exists_minimizerCurve_Ioo_of_no_root hp ht0 hαBar_pos hno_root
    have hanti_Ioc := strictAntiOn_oneDimSigma_Ioc hp ht0 hαBar_pos hno_root
    have hle_all : ∀ σ > 0, oneDimSigma t p αBar ≤ σ := by
      intro σ hσ_pos
      have hσ_mem : σ ∈ γ.domain := hzero.2 hσ_pos
      have hpers_pt : IsPersistentRegMinimizer t.eval p (γ.curve σ) := by
        rw [isPersistentRegMinimizer_iff_exists_persistent_curve]
        exact ⟨γ, hγ_pers, σ, hσ_mem, rfl⟩
      have hpt_Ioc : γ.curve σ ∈ Set.Ioc 0 αBar := hmain (γ.curve σ) hpers_pt
      obtain ⟨_, hσ_eq, _, _⟩ :=
        oneDim_necessary_system_t hp ht0.ne hσ_pos.le (γ.isLocalMin σ hσ_mem)
      rcases eq_or_lt_of_le hpt_Ioc.2 with heq | hlt
      · rw [hσ_eq, heq]
      · rw [hσ_eq]
        exact (hanti_Ioc hpt_Ioc ⟨hαBar_pos, le_rfl⟩ hlt).le
    have hc₀_le : oneDimSigma t p αBar ≤ 0 := by
      by_contra hpos
      push Not at hpos
      linarith [hle_all (oneDimSigma t p αBar / 2) (by linarith)]
    have hc₀_zero : oneDimSigma t p αBar = 0 := le_antisymm hc₀_le hc₀_nonneg
    rw [oneDimSigma_of_pos hp hαBar_pos, div_eq_zero_iff] at hc₀_zero
    exact hc₀_zero.elim (fun h ↦ by linarith) (fun h ↦ absurd h (pow_ne_zero p hαBar_pos.ne'))
  · intro hd0
    obtain ⟨_, γ₀, hγ₀_dom, _, _, _⟩ :=
      exists_minimizerCurve_Ioo_of_no_root hp ht0 hαBar_pos hno_root
    have hc₀_zero : oneDimSigma t p αBar = 0 := by
      rw [oneDimSigma_of_pos hp hαBar_pos, hd0, neg_zero, zero_div]
    obtain ⟨γMax, hext, hmax⟩ := exists_maximal_minimizerCurve_extending γ₀
    rw [MinimizerCurve.extends_iff] at hext
    have hzero : γMax.IsZeroPersistent := by
      rw [MinimizerCurve.isZeroPersistent_iff, MinimizerCurve.isCPersistent_iff]
      exact ⟨le_rfl, by rw [← hc₀_zero, ← hγ₀_dom]; exact hext.1⟩
    have hpers : γMax.IsPersistent := hzero.isPersistent
    have hbnd : γMax.IsBounded := by
      rw [MinimizerCurve.isBounded_iff]
      refine ⟨αBar, ?_⟩
      rintro _ ⟨σ, hσ, rfl⟩
      have hIoc := hmain (γMax.curve σ)
        ((isPersistentRegMinimizer_iff t.eval p _).mpr ⟨γMax, hmax, hpers, σ, hσ, rfl⟩)
      dsimp only
      rw [Real.norm_eq_abs, abs_of_pos hIoc.1]
      exact hIoc.2
    exact ⟨γMax, hmax, hbnd, hzero⟩

/-- Non-maximal phrasing of the bounded $0$-persistent minimizer curve equivalence: under the
hypotheses of the nonempty-root-set characterization, a bounded $0$-persistent minimizer curve
exists if and only if $t'(\bar{\alpha}) = 0$. -/
theorem exists_bounded_zeroPersistent_iff {t : Polynomial ℝ} {p : ℕ} (hp : 1 ≤ p)
    (ht : t.natDegree ≤ p) (ht0 : t.derivative.eval 0 < 0) {αBar : ℝ}
    (hleast : IsLeast (oneDimRootSet t p) αBar)
    (hsimple :
      (t.derivative.eval αBar = 0 ∧ t.derivative.derivative.eval αBar ≠ 0) ∨
      ((oneDimSecondPoly t p).eval αBar = 0 ∧ (oneDimSecondPoly t p).derivative.eval αBar ≠ 0)) :
    (∃ γ : MinimizerCurve t.eval p, γ.IsBounded ∧ γ.IsZeroPersistent) ↔
      t.derivative.eval αBar = 0 := by
  constructor
  · rintro ⟨γ, _, hzero⟩
    obtain ⟨γMax, hext, hmax⟩ := exists_maximal_minimizerCurve_extending γ
    rw [MinimizerCurve.extends_iff] at hext
    rw [MinimizerCurve.isZeroPersistent_iff, MinimizerCurve.isCPersistent_iff] at hzero
    have hzero_max : γMax.IsZeroPersistent := by
      rw [MinimizerCurve.isZeroPersistent_iff, MinimizerCurve.isCPersistent_iff]
      exact ⟨le_rfl, hzero.2.trans hext.1⟩
    have hmain := (one_dimensional_persistent_minimizers_nonempty hp ht ht0 hleast hsimple).1
    have hbnd_max : γMax.IsBounded := by
      rw [MinimizerCurve.isBounded_iff]
      refine ⟨αBar, ?_⟩
      rintro _ ⟨σ, hσ, rfl⟩
      have hIoc := hmain (γMax.curve σ)
        ((isPersistentRegMinimizer_iff t.eval p _).mpr
          ⟨γMax, hmax, hzero_max.isPersistent, σ, hσ, rfl⟩)
      dsimp only
      rw [Real.norm_eq_abs, abs_of_pos hIoc.1]
      exact hIoc.2
    exact (exists_maximal_bounded_zeroPersistent_iff hp ht ht0 hleast hsimple).mp
      ⟨γMax, hmax, hbnd_max, hzero_max⟩
  · intro hd0
    obtain ⟨γ, _, hbnd, hzero⟩ :=
      (exists_maximal_bounded_zeroPersistent_iff hp ht ht0 hleast hsimple).mpr hd0
    exact ⟨γ, hbnd, hzero⟩

end BoundedZeroPersistent

section ReflectionSymmetry

/-- Reflected polynomial $\tilde{t}(\alpha) = t(-\alpha)$ reducing the positive-slope case
$t'(0) > 0$ to the negative-slope case $\tilde{t}'(0) < 0$. -/
noncomputable def reflectPoly (t : Polynomial ℝ) : Polynomial ℝ :=
  t.comp (-Polynomial.X)

/-- Definitional expansion of `reflectPoly`. -/
lemma reflectPoly_def (t : Polynomial ℝ) :
    reflectPoly t = t.comp (-Polynomial.X) := by
  rw [reflectPoly]

/-- `reflectPoly` is an involution: reflecting twice recovers `t`. -/
@[simp]
lemma reflectPoly_reflectPoly (t : Polynomial ℝ) :
    reflectPoly (reflectPoly t) = t := by
  simp [reflectPoly_def, Polynomial.comp_assoc]

/-- Evaluation of `reflectPoly t` at `α` equals `t.eval (-α)`. -/
@[simp]
lemma eval_reflectPoly (t : Polynomial ℝ) (α : ℝ) :
    (reflectPoly t).eval α = t.eval (-α) := by
  simp [reflectPoly_def]

/-- `reflectPoly` preserves `natDegree`. -/
@[simp]
lemma natDegree_reflectPoly (t : Polynomial ℝ) :
    (reflectPoly t).natDegree = t.natDegree := by
  apply le_antisymm
  · calc (reflectPoly t).natDegree
        ≤ t.natDegree * (-Polynomial.X : Polynomial ℝ).natDegree := by
          rw [reflectPoly_def]; exact Polynomial.natDegree_comp_le
      _ = t.natDegree := by simp
  · calc t.natDegree = (reflectPoly (reflectPoly t)).natDegree := by rw [reflectPoly_reflectPoly]
      _ ≤ (reflectPoly t).natDegree * (-Polynomial.X : Polynomial ℝ).natDegree := by
          rw [reflectPoly_def]; exact Polynomial.natDegree_comp_le
      _ = (reflectPoly t).natDegree := by simp

/-- Derivative evaluation of `reflectPoly t`: $\tilde{t}'(\alpha) = -t'(-\alpha)$. -/
@[simp]
lemma eval_derivative_reflectPoly (t : Polynomial ℝ) (α : ℝ) :
    (reflectPoly t).derivative.eval α = -t.derivative.eval (-α) := by
  rw [reflectPoly_def, Polynomial.derivative_comp]
  simp

/-- Regularized model symmetry under reflection:
`regModel (reflectPoly t).eval p σ α = regModel t.eval p σ (-α)`. -/
lemma regModel_reflectPoly (t : Polynomial ℝ) (p : ℕ) (σ α : ℝ) :
    regModel (reflectPoly t).eval p σ α = regModel t.eval p σ (-α) := by
  simp [regModel_def]

private lemma isLocalMin_reflect_aux {f g : ℝ → ℝ} (hfg : ∀ x : ℝ, f x = g (-x)) {α : ℝ}
    (hmin : IsLocalMin g (-α)) : IsLocalMin f α := by
  have hev : ∀ᶠ x in 𝓝 α, g (-α) ≤ g (-x) :=
    (continuous_neg.continuousAt (x := α)).eventually hmin
  refine hev.mono fun x hx ↦ ?_
  rw [hfg α, hfg x]
  exact hx

/-- Local-minimizer reflection equivalence for `reflectPoly`. -/
theorem isLocalMin_regModel_reflectPoly_iff (t : Polynomial ℝ) (p : ℕ) (σ α : ℝ) :
    IsLocalMin (regModel (reflectPoly t).eval p σ) α ↔
      IsLocalMin (regModel t.eval p σ) (-α) := by
  refine ⟨fun hmin ↦ ?_, isLocalMin_reflect_aux (regModel_reflectPoly t p σ)⟩
  exact isLocalMin_reflect_aux (g := regModel (reflectPoly t).eval p σ)
    (fun x ↦ by rw [regModel_reflectPoly, neg_neg]) (by rwa [neg_neg])

/-- Persistent regularized minimizer symmetry under reflection: $\alpha$ is a persistent
regularized minimizer of $\tilde{t}$ if and only if $-\alpha$ is a persistent regularized
minimizer of $t$. -/
theorem isPersistentRegMinimizer_reflectPoly_iff (t : Polynomial ℝ) (p : ℕ) (α : ℝ) :
    IsPersistentRegMinimizer (reflectPoly t).eval p α ↔
      IsPersistentRegMinimizer t.eval p (-α) := by
  have haux : ∀ (q : Polynomial ℝ) (x : ℝ),
      IsPersistentRegMinimizer q.eval p (-x) →
        IsPersistentRegMinimizer (reflectPoly q).eval p x := by
    intro q x hx
    rw [isPersistentRegMinimizer_iff_exists_persistent_curve] at hx ⊢
    rcases hx with ⟨γ, hpers, σ, hσ, hcurve⟩
    let γRefl : MinimizerCurve (reflectPoly q).eval p :=
      { domain := γ.domain
        curve := fun s ↦ -γ.curve s
        nonempty := γ.nonempty
        subset_nonneg := γ.subset_nonneg
        ordConnected := γ.ordConnected
        continuousOn := γ.continuousOn.neg
        isLocalMin := fun s hs ↦ by
          rw [isLocalMin_regModel_reflectPoly_iff, neg_neg]
          exact γ.isLocalMin s hs }
    have hpers_refl : γRefl.IsPersistent := by
      rw [MinimizerCurve.isPersistent_iff] at hpers ⊢
      rcases hpers with ⟨c, hc⟩
      rw [MinimizerCurve.isCPersistent_iff] at hc
      exact ⟨c, (MinimizerCurve.isCPersistent_iff γRefl c).mpr hc⟩
    exact ⟨γRefl, hpers_refl, σ, hσ, by dsimp [γRefl]; rw [hcurve, neg_neg]⟩
  refine ⟨fun h ↦ ?_, haux t α⟩
  have h2 := haux (reflectPoly t) (-α) (by rwa [neg_neg])
  rwa [reflectPoly_reflectPoly] at h2

/-- Positive-slope ($t'(0) > 0$) persistent-minimizer characterization when the reflected root set
is empty: persistent regularized minimizers of $t$ are precisely $(-\infty, 0)$. -/
theorem one_dimensional_persistent_minimizers_pos_deriv_empty {t : Polynomial ℝ} {p : ℕ}
    (hp : 1 ≤ p) (ht : t.natDegree ≤ p) (ht0 : 0 < t.derivative.eval 0)
    (hempty : oneDimRootSet (reflectPoly t) p = ∅) :
    ∀ α : ℝ, IsPersistentRegMinimizer t.eval p α ↔ α < 0 := by
  have ht_refl : (reflectPoly t).natDegree ≤ p := by rwa [natDegree_reflectPoly]
  have ht0_refl : (reflectPoly t).derivative.eval 0 < 0 := by
    rw [eval_derivative_reflectPoly, neg_zero, neg_lt_zero]
    exact ht0
  have hempty_thm := (one_dimensional_persistent_minimizers_empty hp ht_refl ht0_refl hempty).1
  intro α
  calc IsPersistentRegMinimizer t.eval p α
      ↔ IsPersistentRegMinimizer t.eval p (-(-α)) := by rw [neg_neg]
    _ ↔ IsPersistentRegMinimizer (reflectPoly t).eval p (-α) :=
        (isPersistentRegMinimizer_reflectPoly_iff t p (-α)).symm
    _ ↔ 0 < -α := hempty_thm (-α)
    _ ↔ α < 0 := neg_pos

/-- Positive-slope ($t'(0) > 0$) persistent-minimizer characterization when the reflected root set
has least element $\bar{\alpha}$ satisfying the simple-root condition: all persistent regularized
minimizers of $t$ lie in $[-\bar{\alpha}, 0)$ and every point in $(-\bar{\alpha}, 0)$ is a
persistent regularized minimizer of $t$. -/
theorem one_dimensional_persistent_minimizers_pos_deriv_nonempty {t : Polynomial ℝ} {p : ℕ}
    (hp : 1 ≤ p) (ht : t.natDegree ≤ p) (ht0 : 0 < t.derivative.eval 0) {αBar : ℝ}
    (hleast : IsLeast (oneDimRootSet (reflectPoly t) p) αBar)
    (hsimple :
      ((reflectPoly t).derivative.eval αBar = 0 ∧
        (reflectPoly t).derivative.derivative.eval αBar ≠ 0) ∨
      ((oneDimSecondPoly (reflectPoly t) p).eval αBar = 0 ∧
        (oneDimSecondPoly (reflectPoly t) p).derivative.eval αBar ≠ 0)) :
    (∀ α : ℝ, IsPersistentRegMinimizer t.eval p α → α ∈ Set.Ico (-αBar) 0) ∧
      (∀ α ∈ Set.Ioo (-αBar) 0, IsPersistentRegMinimizer t.eval p α) := by
  have ht_refl : (reflectPoly t).natDegree ≤ p := by rwa [natDegree_reflectPoly]
  have ht0_refl : (reflectPoly t).derivative.eval 0 < 0 := by
    rw [eval_derivative_reflectPoly, neg_zero, neg_lt_zero]
    exact ht0
  obtain ⟨hsub, hsup⟩ :=
    one_dimensional_persistent_minimizers_nonempty hp ht_refl ht0_refl hleast hsimple
  refine ⟨fun α hpers ↦ ?_, fun α hα ↦ ?_⟩
  · have hmem := hsub (-α) ((isPersistentRegMinimizer_reflectPoly_iff t p (-α)).mpr
      (by rwa [neg_neg]))
    exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  · have hpers_neg := hsup (-α) ⟨by linarith [hα.2], by linarith [hα.1]⟩
    have h := (isPersistentRegMinimizer_reflectPoly_iff t p (-α)).mp hpers_neg
    rwa [neg_neg] at h

end ReflectionSymmetry

section DiscontinuityWitness

/-- Third-order Taylor polynomial $t(s) = -10 s^3 + 12 s^2 - 5 s$ at $x = 0$ of the quartic
objective $f(x) = 3x^4 - 10x^3 + 12x^2 - 5x$, exhibiting minimizer-curve discontinuity and
transient regularized minimizers at order $p = 3$. -/
noncomputable def fig4Poly : Polynomial ℝ :=
  -10 * Polynomial.X ^ 3 + 12 * Polynomial.X ^ 2 - 5 * Polynomial.X

/-- Definitional expansion of `fig4Poly`. -/
lemma fig4Poly_def :
    fig4Poly = -10 * Polynomial.X ^ 3 + 12 * Polynomial.X ^ 2 - 5 * Polynomial.X := by
  rw [fig4Poly]

/-- Evaluation of `fig4Poly` at `s`. -/
@[simp]
lemma eval_fig4Poly (s : ℝ) :
    fig4Poly.eval s = -10 * s ^ 3 + 12 * s ^ 2 - 5 * s := by
  simp [fig4Poly_def]

/-- Degree bound $\deg(\mathrm{fig4Poly}) \le 3$. -/
lemma natDegree_fig4Poly_le : fig4Poly.natDegree ≤ 3 := by
  rw [fig4Poly_def]
  compute_degree!

/-- Left positive critical root $\alpha_{\mathrm{left}} = (4 - \sqrt{7/2}) / 5$. -/
noncomputable def fig4AlphaLeft : ℝ :=
  (4 - Real.sqrt (7 / 2)) / 5

/-- Definitional expansion of `fig4AlphaLeft`. -/
lemma fig4AlphaLeft_def : fig4AlphaLeft = (4 - Real.sqrt (7 / 2)) / 5 := by
  rw [fig4AlphaLeft]

/-- Right positive critical root $\alpha_{\mathrm{right}} = (4 + \sqrt{7/2}) / 5$. -/
noncomputable def fig4AlphaRight : ℝ :=
  (4 + Real.sqrt (7 / 2)) / 5

/-- Definitional expansion of `fig4AlphaRight`. -/
lemma fig4AlphaRight_def : fig4AlphaRight = (4 + Real.sqrt (7 / 2)) / 5 := by
  rw [fig4AlphaRight]

private lemma eval_derivative_fig4Poly (s : ℝ) :
    fig4Poly.derivative.eval s = -30 * s ^ 2 + 24 * s - 5 := by
  rw [fig4Poly_def]
  simp
  ring

private lemma eval_second_deriv_fig4Poly (s : ℝ) :
    fig4Poly.derivative.derivative.eval s = -60 * s + 24 := by
  rw [fig4Poly_def]
  simp
  ring

/-- Strict derivative negativity $t'(s) = -30 s^2 + 24 s - 5 < 0$ everywhere on $\mathbb{R}$ for
`fig4Poly`. -/
theorem fig4Poly_derivative_eval_neg (s : ℝ) : fig4Poly.derivative.eval s < 0 := by
  rw [eval_derivative_fig4Poly]
  nlinarith [sq_nonneg (s - 2 / 5)]

/-- Factored form of `oneDimSecondPoly fig4Poly 3`:
$q(s) = 30 s^2 - 48 s + 15 = 30 (s - \alpha_{\mathrm{left}})(s - \alpha_{\mathrm{right}})$. -/
theorem eval_oneDimSecondPoly_fig4Poly (s : ℝ) :
    (oneDimSecondPoly fig4Poly 3).eval s =
      30 * (s - fig4AlphaLeft) * (s - fig4AlphaRight) := by
  rw [eval_oneDimSecondPoly, eval_second_deriv_fig4Poly, eval_derivative_fig4Poly,
    fig4AlphaLeft_def, fig4AlphaRight_def]
  have hsq : Real.sqrt (7 / 2) ^ 2 = 7 / 2 := Real.sq_sqrt (by positivity)
  nlinarith [hsq]

/-- Ordering bounds $0 < \alpha_{\mathrm{left}} < 1 < \alpha_{\mathrm{right}} < 2$. -/
theorem fig4Alpha_bounds :
    0 < fig4AlphaLeft ∧ fig4AlphaLeft < 1 ∧ 1 < fig4AlphaRight ∧ fig4AlphaRight < 2 := by
  have hsq : Real.sqrt (7 / 2) ^ 2 = 7 / 2 := Real.sq_sqrt (by positivity)
  have hpos : 0 < Real.sqrt (7 / 2) := Real.sqrt_pos.mpr (by positivity)
  have hgt1 : (1 : ℝ) < Real.sqrt (7 / 2) := by nlinarith
  have hlt4 : Real.sqrt (7 / 2) < 4 := by nlinarith
  rw [fig4AlphaLeft_def, fig4AlphaRight_def]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Exact root-set identification and least-root / simple-root verification for `fig4Poly` at
$p = 3$: $\mathcal{R}_+ = \{\alpha_{\mathrm{left}}, \alpha_{\mathrm{right}}\}$, its least element
is $\alpha_{\mathrm{left}}$, and $\alpha_{\mathrm{left}}$ is a simple root of
`oneDimSecondPoly fig4Poly 3`. -/
theorem fig4_isLeast_oneDimRootSet :
    oneDimRootSet fig4Poly 3 = {fig4AlphaLeft, fig4AlphaRight} ∧
      IsLeast (oneDimRootSet fig4Poly 3) fig4AlphaLeft ∧
      (oneDimSecondPoly fig4Poly 3).eval fig4AlphaLeft = 0 ∧
      (oneDimSecondPoly fig4Poly 3).derivative.eval fig4AlphaLeft ≠ 0 := by
  obtain ⟨hl_pos, hl_lt1, h1_ltr, _⟩ := fig4Alpha_bounds
  have hl_lt_r : fig4AlphaLeft < fig4AlphaRight := hl_lt1.trans h1_ltr
  have hset : oneDimRootSet fig4Poly 3 = {fig4AlphaLeft, fig4AlphaRight} := by
    ext α
    rw [mem_oneDimRootSet_iff, eval_oneDimSecondPoly_fig4Poly]
    constructor
    · rintro ⟨_, hd | hq⟩
      · exact absurd hd (fig4Poly_derivative_eval_neg α).ne
      · have hprod : (α - fig4AlphaLeft) * (α - fig4AlphaRight) = 0 := by linarith
        rcases mul_eq_zero.mp hprod with h1 | h2
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (sub_eq_zero.mp h2)
    · rintro (rfl | rfl)
      · exact ⟨hl_pos, Or.inr (by ring)⟩
      · exact ⟨hl_pos.trans hl_lt_r, Or.inr (by ring)⟩
  have hleast : IsLeast (oneDimRootSet fig4Poly 3) fig4AlphaLeft := by
    rw [hset]
    refine ⟨Or.inl rfl, ?_⟩
    rintro α (rfl | rfl)
    · exact le_rfl
    · exact hl_lt_r.le
  have hq0 : (oneDimSecondPoly fig4Poly 3).eval fig4AlphaLeft = 0 := by
    rw [eval_oneDimSecondPoly_fig4Poly]; ring
  have hqd_ne : (oneDimSecondPoly fig4Poly 3).derivative.eval fig4AlphaLeft ≠ 0 := by
    have hqd_eval : (oneDimSecondPoly fig4Poly 3).derivative.eval fig4AlphaLeft =
        60 * fig4AlphaLeft - 48 := by
      rw [oneDimSecondPoly_def, fig4Poly_def]
      simp
      ring
    rw [hqd_eval, fig4AlphaLeft_def]
    have hpos : 0 < Real.sqrt (7 / 2) := Real.sqrt_pos.mpr (by positivity)
    linarith
  exact ⟨hset, hleast, hq0, hqd_ne⟩

/-- Exact persistent-minimizer interval for `fig4Poly` at $p = 3$: all persistent regularized
minimizers lie in $(0, \alpha_{\mathrm{left}}]$, and every $\alpha \in (0, \alpha_{\mathrm{left}})$
is a persistent regularized minimizer (in fact $\alpha_{\mathrm{left}}$ itself is not a regularized
minimizer, so persistent regularized minimizers are precisely $(0, \alpha_{\mathrm{left}})$). -/
theorem fig4_persistent_iff :
    ∀ α : ℝ, IsPersistentRegMinimizer fig4Poly.eval 3 α ↔ α ∈ Set.Ioo 0 fig4AlphaLeft := by
  obtain ⟨_, hleast, hq0, hqd_ne⟩ := fig4_isLeast_oneDimRootSet
  obtain ⟨hl_pos, hl_lt1, h1_ltr, _⟩ := fig4Alpha_bounds
  have hl_lt_r : fig4AlphaLeft < fig4AlphaRight := hl_lt1.trans h1_ltr
  obtain ⟨hsub, hsup⟩ := one_dimensional_persistent_minimizers_nonempty
    (by decide : 1 ≤ 3) natDegree_fig4Poly_le (fig4Poly_derivative_eval_neg 0) hleast
    (Or.inr ⟨hq0, hqd_ne⟩)
  intro α
  refine ⟨fun hpers ↦ ?_, fun hα ↦ hsup α hα⟩
  have hIoc := hsub α hpers
  refine ⟨hIoc.1, lt_of_le_of_ne hIoc.2 ?_⟩
  rintro rfl
  have hreg := hpers.isRegMinimizer
  rw [isRegMinimizer_iff] at hreg
  rcases hreg with ⟨σ, hσ, hmin⟩
  obtain ⟨_, hσ_eq, _, _⟩ :=
    oneDim_necessary_system_t (by decide : 1 ≤ 3) (fig4Poly_derivative_eval_neg 0).ne hσ hmin
  let c₁ := oneDimSigma fig4Poly 3 fig4AlphaLeft
  have hstrict_inc : StrictMonoOn (oneDimSigma fig4Poly 3)
      (Set.Icc fig4AlphaLeft ((fig4AlphaLeft + fig4AlphaRight) / 2)) := by
    have hmid_lt : (fig4AlphaLeft + fig4AlphaRight) / 2 < fig4AlphaRight := by linarith
    refine strictMonoOn_of_deriv_pos
      (convex_Icc fig4AlphaLeft ((fig4AlphaLeft + fig4AlphaRight) / 2))
      (continuousOn_oneDimSigma_of_subset_Ioi (by decide : 1 ≤ 3)
        fun x hx ↦ lt_of_lt_of_le hl_pos hx.1) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hx_pos : 0 < x := hl_pos.trans hx.1
    rw [(hasDerivAt_oneDimSigma_of_pos (by decide : 1 ≤ 3) hx_pos).deriv,
      eval_oneDimSecondPoly_fig4Poly]
    have hq_neg : 30 * (x - fig4AlphaLeft) * (x - fig4AlphaRight) < 0 := by
      have h1 : 0 < x - fig4AlphaLeft := sub_pos.mpr hx.1
      have h2 : x - fig4AlphaRight < 0 := sub_neg.mpr (hx.2.trans hmid_lt)
      nlinarith
    exact div_pos (neg_pos.mpr hq_neg) (pow_pos hx_pos 4)
  have hanti_model : StrictAntiOn (regModel fig4Poly.eval 3 c₁)
      (Set.Icc fig4AlphaLeft ((fig4AlphaLeft + fig4AlphaRight) / 2)) := by
    refine strictAntiOn_of_deriv_neg
      (convex_Icc fig4AlphaLeft ((fig4AlphaLeft + fig4AlphaRight) / 2))
      (fun u _ ↦ (hasDerivAt_regModel_poly fig4Poly (by decide : 1 ≤ 3) c₁ u)
        |>.continuousAt.continuousWithinAt) ?_
    intro u hu
    rw [interior_Icc] at hu
    have hu_pos : 0 < u := hl_pos.trans hu.1
    rw [(hasDerivAt_regModel_poly fig4Poly (by decide : 1 ≤ 3) c₁ u).deriv, abs_of_pos hu_pos]
    have hc₁_lt : c₁ < oneDimSigma fig4Poly 3 u :=
      hstrict_inc ⟨le_rfl, by linarith⟩ ⟨hu.1.le, hu.2.le⟩ hu.1
    rw [oneDimSigma_of_pos (by decide : 1 ≤ 3) hu_pos] at hc₁_lt
    have hmul_lt : c₁ * u ^ 3 < -fig4Poly.derivative.eval u :=
      (lt_div_iff₀ (pow_pos hu_pos 3)).mp hc₁_lt
    have hpow : c₁ * u ^ (3 - 1) * u = c₁ * u ^ 3 := by ring
    linarith
  rw [hσ_eq] at hmin
  obtain ⟨δ, hδ_pos, hδ_min⟩ := Metric.eventually_nhds_iff.mp hmin
  set u := min ((fig4AlphaLeft + fig4AlphaRight) / 2) (fig4AlphaLeft + δ / 2)
  have hu_gt : fig4AlphaLeft < u := lt_min (by linarith) (by linarith)
  have hu_dist : dist u fig4AlphaLeft < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu_gt)]
    linarith [min_le_right ((fig4AlphaLeft + fig4AlphaRight) / 2) (fig4AlphaLeft + δ / 2)]
  have hlt_val : regModel fig4Poly.eval 3 c₁ u < regModel fig4Poly.eval 3 c₁ fig4AlphaLeft :=
    hanti_model ⟨le_rfl, by linarith⟩ ⟨hu_gt.le, min_le_left _ _⟩ hu_gt
  linarith [hδ_min hu_dist]

/-- No point in $(\alpha_{\mathrm{left}}, \alpha_{\mathrm{right}})$ is a regularized minimizer of
`fig4Poly`, and every $\alpha > \alpha_{\mathrm{right}}$ is a transient regularized minimizer of
`fig4Poly`. -/
theorem fig4_transient_of_gt :
    (∀ α ∈ Set.Ioo fig4AlphaLeft fig4AlphaRight, ¬ IsRegMinimizer fig4Poly.eval 3 α) ∧
      (∀ α > fig4AlphaRight, IsTransientRegMinimizer fig4Poly.eval 3 α) := by
  obtain ⟨hl_pos, hl_lt1, h1_ltr, _⟩ := fig4Alpha_bounds
  have hr_pos : 0 < fig4AlphaRight := hl_pos.trans (hl_lt1.trans h1_ltr)
  refine ⟨fun α hα hreg ↦ ?_, fun α hα ↦ ?_⟩
  · have hα_pos : 0 < α := hl_pos.trans hα.1
    have hnec := (oneDim_pos_isRegMinimizer_necessary (by decide : 1 ≤ 3) hα_pos hreg).2
    rw [eval_oneDimSecondPoly_fig4Poly] at hnec
    have h1 : 0 < α - fig4AlphaLeft := sub_pos.mpr hα.1
    have h2 : α - fig4AlphaRight < 0 := sub_neg.mpr hα.2
    nlinarith
  · rw [isTransientRegMinimizer_iff]
    have hα_pos : 0 < α := hr_pos.trans hα
    have hq_pos : 0 < (oneDimSecondPoly fig4Poly 3).eval α := by
      rw [eval_oneDimSecondPoly_fig4Poly]
      have h1 : 0 < α - fig4AlphaLeft := by linarith
      have h2 : 0 < α - fig4AlphaRight := sub_pos.mpr hα
      nlinarith
    obtain ⟨hσ_pos, hmin⟩ := oneDim_pos_strict_sufficient (by decide : 1 ≤ 3) hα_pos
      (fig4Poly_derivative_eval_neg α) hq_pos
    have hreg : IsRegMinimizer fig4Poly.eval 3 α :=
      (isRegMinimizer_iff fig4Poly.eval 3 α).mpr ⟨oneDimSigma fig4Poly 3 α, hσ_pos.le, hmin⟩
    have hnot_pers : ¬ IsPersistentRegMinimizer fig4Poly.eval 3 α := by
      rw [fig4_persistent_iff]
      intro hmem
      linarith [hmem.2]
    exact ⟨hreg, hnot_pers⟩

/-- Concrete transient-minimizer witness $\alpha = 2$ for `fig4Poly` at $p = 3$. -/
theorem fig4_transient_witness : IsTransientRegMinimizer fig4Poly.eval 3 2 :=
  fig4_transient_of_gt.2 2 fig4Alpha_bounds.2.2.2

/-- `fig4Poly` admits no $0$-persistent minimizer curve at order $p = 3$. -/
theorem fig4_not_exists_zeroPersistent :
    ¬ ∃ γ : MinimizerCurve fig4Poly.eval 3, γ.IsZeroPersistent := by
  rintro ⟨γ, hzero⟩
  obtain ⟨_, hleast, hq0, hqd_ne⟩ := fig4_isLeast_oneDimRootSet
  obtain ⟨γMax, hext, hmax⟩ := exists_maximal_minimizerCurve_extending γ
  rw [MinimizerCurve.extends_iff] at hext
  rw [MinimizerCurve.isZeroPersistent_iff, MinimizerCurve.isCPersistent_iff] at hzero
  have hzero_max : γMax.IsZeroPersistent := by
    rw [MinimizerCurve.isZeroPersistent_iff, MinimizerCurve.isCPersistent_iff]
    exact ⟨le_rfl, hzero.2.trans hext.1⟩
  have hmain := (one_dimensional_persistent_minimizers_nonempty
    (by decide : 1 ≤ 3) natDegree_fig4Poly_le (fig4Poly_derivative_eval_neg 0) hleast
    (Or.inr ⟨hq0, hqd_ne⟩)).1
  have hbnd_max : γMax.IsBounded := by
    rw [MinimizerCurve.isBounded_iff]
    refine ⟨fig4AlphaLeft, ?_⟩
    rintro _ ⟨σ, hσ, rfl⟩
    have hIoc := hmain (γMax.curve σ)
      ((isPersistentRegMinimizer_iff fig4Poly.eval 3 _).mpr
        ⟨γMax, hmax, hzero_max.isPersistent, σ, hσ, rfl⟩)
    dsimp only
    rw [Real.norm_eq_abs, abs_of_pos hIoc.1]
    exact hIoc.2
  have hd0 := (exists_maximal_bounded_zeroPersistent_iff
    (by decide : 1 ≤ 3) natDegree_fig4Poly_le (fig4Poly_derivative_eval_neg 0) hleast
    (Or.inr ⟨hq0, hqd_ne⟩)).mp ⟨γMax, hmax, hbnd_max, hzero_max⟩
  exact (fig4Poly_derivative_eval_neg fig4AlphaLeft).ne hd0

/-- Exact critical regularization parameters
$c_1 = \sigma(\alpha_{\mathrm{left}}) = \frac{176}{25} - \frac{28\sqrt{14}}{25}$ and
$c_2 = \sigma(\alpha_{\mathrm{right}}) = \frac{176}{25} + \frac{28\sqrt{14}}{25}$ separating the
persistent and transient branches of `fig4Poly` at $p = 3$. -/
theorem fig4_critical_sigma_values :
    oneDimSigma fig4Poly 3 fig4AlphaLeft = 176 / 25 - 28 * Real.sqrt 14 / 25 ∧
      oneDimSigma fig4Poly 3 fig4AlphaRight = 176 / 25 + 28 * Real.sqrt 14 / 25 := by
  obtain ⟨hl_pos, hl_lt1, h1_ltr, _⟩ := fig4Alpha_bounds
  have hr_pos : 0 < fig4AlphaRight := hl_pos.trans (hl_lt1.trans h1_ltr)
  have hsq14 : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by positivity)
  have hsqrt_rel : Real.sqrt (7 / 2) = Real.sqrt 14 / 2 := by
    have hpos : 0 ≤ Real.sqrt 14 / 2 := by positivity
    rw [← Real.sqrt_sq hpos]
    congr 1
    nlinarith [hsq14]
  refine ⟨?_, ?_⟩
  · rw [oneDimSigma_of_pos (by decide : 1 ≤ 3) hl_pos, eval_derivative_fig4Poly]
    have hl_ne : fig4AlphaLeft ^ 3 ≠ 0 := pow_ne_zero 3 hl_pos.ne'
    rw [div_eq_iff hl_ne, fig4AlphaLeft_def, hsqrt_rel]
    nlinarith [hsq14, mul_self_nonneg (Real.sqrt 14)]
  · rw [oneDimSigma_of_pos (by decide : 1 ≤ 3) hr_pos, eval_derivative_fig4Poly]
    have hr_ne : fig4AlphaRight ^ 3 ≠ 0 := pow_ne_zero 3 hr_pos.ne'
    rw [div_eq_iff hr_ne, fig4AlphaRight_def, hsqrt_rel]
    nlinarith [hsq14, mul_self_nonneg (Real.sqrt 14)]

end DiscontinuityWitness

end Papers.arxiv_2501_00404

end
