module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. D. García-Saldaña, A. Gasull,
   S. Rebollo-Perdomo, "A new family of integrable differential systems in arbitrary dimension",
   arXiv:2501.17946 (v1), https://arxiv.org/abs/2501.17946v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.AutonomousIntegrability.Defs
public import PaperLib.Dynamics.Flow.AutonomousIntegrability.Pullback
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2501_17946.PowerHelpers

import PaperLib.Analysis.Analytic.ZeroSet
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Real.Sqrt

/-!
# Planar Power, Lotka–Volterra, and Degenerate-Differential Systems

This module formalizes Examples 3, 6, 7, and 8 from Section 3 of `arXiv:2501.17946v1`:

1. **Degenerate global center with `C^k` first integral** (Example 3): for each `k : ℕ` and
   `a = √2 + k`, pulling back the linear saddle `G_k` along `Φ(x, y) = (x^2, y^2)` produces a
   cubic planar system with unique equilibrium `0` and explicit `C^k` first integral `H(x, y)` on
   `ℝ²`.
2. **Four-parameter Lotka–Volterra family** (Example 6): pulling back `G(u, v) = ((b+B)u, Bv-c)`
   along `Φ(x, y) = (xy, y - (a/B)x)` yields local `C^ω` complete integrability at `0`, explicit
   local `C^ω` first integrals `I` and `H`, and global polynomial integrability when
   `b = -(p + q) B / q`.
3. **Second Lotka–Volterra family** (Example 7): for `b B < 0`, pulling back
   `G(u, v) = (u, (B/b)v)` along `Φ(x, y) = (x, cy + axy + (b/2)y^2)` yields global `C^l`
   complete integrability on `ℝ²` (`l = ⌊-b/B⌋` or `l = ⌊-B/b⌋`, with `max ≥ 1`) and global
   polynomial complete integrability when `-b / B = p / q ∈ ℚ⁺`.
4. **Degenerate-differential planar example** (Example 8): for `Φ(x, y) = (x, s(x))` and
   `G(u, v) = (1, 2u)`, `det(DΦ) ≡ 0` and `Φ` does not preserve dimension, yet
   `H(x, y) = x^2 + s(x)` and `J(x, y) = x` are first integrals of `(0, 2x - s'(x))` (while
   `I(u, v) = u^2 - v` is the true first integral of `G`, rather than `u^2 + v`).

## Main declarations

- **Example 3**: `ex3Param`, `ex3G`, `ex3Phi`, `ex3Field`, `ex3I`, `ex3H`, `ex3Param_pos`,
  `irrational_ex3Param`, `adjugate_ex3Phi_mulVec`, `det_coordJacobianMatrix_ex3Phi`,
  `preservesDimensionOn_ex3Phi`, `ex3Field_eq_zero_iff`, `contDiff_ex3I`, `contDiff_ex3H`,
  `ex3G_firstIntegralOn_univ`, `ex3G_completelyIntegrableOn_univ`,
  `ex3Field_firstIntegralOn_univ`, `ex3Field_completelyIntegrableOn_univ`.
- **Example 6**: `ex6Field`, `ex6Phi`, `ex6G`, `ex6I`, `ex6H`, `ex6PolyH`,
  `adjugate_ex6Phi_mulVec`, `det_coordJacobianMatrix_ex6Phi`, `preservesDimensionOn_ex6Phi`,
  `ex6Field_locallyCompletelyIntegrableAt_zero`, `ex6G_firstIntegralOn`, `ex6Field_firstIntegralOn`,
  `ex6Field_locallyFirstIntegralAt_zero`, `ex6Field_polynomiallyFirstIntegralOn_univ`,
  `ex6Field_polynomiallyCompletelyIntegrableOn_univ`.
- **Example 7**: `ex7Field`, `ex7Phi`, `ex7G`, `ex7PolyI`, `ex7PolyH`, `ex7I₁`, `ex7H₁`,
  `ex7I₂`, `ex7H₂`, `adjugate_ex7Phi_mulVec`, `det_coordJacobianMatrix_ex7Phi`,
  `preservesDimensionOn_ex7Phi`, `ex7G_polynomiallyFirstIntegralOn_univ`,
  `ex7G_polynomiallyCompletelyIntegrableOn_univ`, `ex7Field_polynomiallyFirstIntegralOn_univ`,
  `ex7Field_polynomiallyCompletelyIntegrableOn_univ`, `contDiff_ex7I₁`, `contDiff_ex7H₁`,
  `ex7G_firstIntegralOn_univ_left`, `ex7G_completelyIntegrableOn_univ_left`,
  `ex7Field_firstIntegralOn_univ_left`, `ex7Field_completelyIntegrableOn_univ_left`,
  `contDiff_ex7I₂`, `contDiff_ex7H₂`, `ex7G_firstIntegralOn_univ_right`,
  `ex7G_completelyIntegrableOn_univ_right`, `ex7Field_firstIntegralOn_univ_right`,
  `ex7Field_completelyIntegrableOn_univ_right`, `ex7Field_exists_completelyIntegrableOn_univ`.
- **Example 8**: `ex8Phi`, `ex8G`, `ex8Field`, `ex8I`, `ex8H`, `ex8J`,
  `adjugate_ex8Phi_mulVec`, `det_coordJacobianMatrix_ex8Phi`, `not_preservesDimensionOn_ex8Phi`,
  `ex8G_firstIntegralOn_univ`, `not_ex8G_firstIntegralOn_add`, `ex8H_isFirstIntegralOn`,
  `ex8J_polynomiallyFirstIntegralOn`, `ex8J_isFirstIntegralOn`,
  `ex8Field_polynomiallyCompletelyIntegrableOn`, `ex8Field_completelyIntegrableOn`.

## Source correspondence

From `main.tex` (Section 3, `arXiv:2501.17946v1`):
- Example 3 (lines 575–613).
- Example 6 (lines 713–755), Example 7 (lines 757–806), and
  Example 8 (lines 811–836).

## Formalization Notes

- In Example 8 (lines 833–835), `I(u, v) = u^2 + v`
  is stated as a first integral of `G(u, v) = (1, 2u)^T`, whereas `∇I(u, v) · G(u, v) = 4u ≠ 0`
  (`not_ex8G_firstIntegralOn_add`); the true reduced first integral is `I(u, v) = u^2 - v`
  (`ex8I`, `ex8G_firstIntegralOn_univ`), while `H(x, y) = x^2 + s(x)` remains a `C^2` first
  integral of `(0, 2x - s'(x))` (`ex8H_isFirstIntegralOn`).
-/

public section

namespace Papers.arxiv_2501_17946

open PaperLib.Dynamics MeasureTheory Set
open scoped ContDiff Matrix Topology

section Helpers

private lemma analyticAt_coord2 (i : Fin 2) (x : Fin 2 → ℝ) :
    AnalyticAt ℝ (fun y : Fin 2 → ℝ ↦ y i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).analyticAt x

private lemma contDiff_coord2 (k : ℕ∞ω) (i : Fin 2) :
    ContDiff ℝ k (fun y : Fin 2 → ℝ ↦ y i) :=
  (AnalyticOnNhd.contDiff (fun x _ ↦ analyticAt_coord2 i x)).of_le le_top

private lemma contDiff_coord2_pow (k : ℕ∞ω) (i : Fin 2) (m : ℕ) :
    ContDiff ℝ k (fun y : Fin 2 → ℝ ↦ y i ^ m) :=
  (AnalyticOnNhd.contDiff (fun x _ ↦ (analyticAt_coord2 i x).pow m)).of_le le_top

private lemma partialDeriv_coord2 (i j : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv i (fun y ↦ y j) x = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp only [partialDeriv_coord_self, ↓reduceIte]
  · simp only [partialDeriv_coord_of_ne h, h, ↓reduceIte]

private lemma partialDeriv_pow2 {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ} (i : Fin 2)
    (hf : DifferentiableAt ℝ f x) (m : ℕ) :
    partialDeriv i (fun y ↦ f y ^ m) x = (m : ℝ) * f x ^ (m - 1) * partialDeriv i f x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hfun : (fun y ↦ f y ^ (m + 1)) = fun y ↦ f y ^ m * f y := funext fun y ↦ pow_succ (f y) m
    rw [hfun, partialDeriv_mul i (by fun_prop) hf, ih]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hmp : f x ^ (m - 1) * f x = f x ^ m := by
        conv_rhs => rw [← Nat.sub_add_cancel hm, pow_succ]
      push_cast; linear_combination (m : ℝ) * partialDeriv i f x * hmp

private lemma partialDeriv_pow_two2 {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ} (i : Fin 2)
    (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y ↦ f y ^ 2) x = 2 * f x * partialDeriv i f x := by
  simpa using partialDeriv_pow2 i hf 2

private lemma partialDeriv_mul_signedOrAbsRpow {p : ℝ} {f g : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (i : Fin 2) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hgx : g x ≠ 0) :
    partialDeriv i (fun y ↦ f y * signedOrAbsRpow p (g y)) x =
      partialDeriv i f x * signedOrAbsRpow p (g x) +
        f x * ((p * signedOrAbsRpow p (g x) / g x) * partialDeriv i g x) := by
  have hd : DifferentiableAt ℝ (fun y ↦ signedOrAbsRpow p (g y)) x :=
    DifferentiableAt.comp x (hasDerivAt_signedOrAbsRpow_of_ne hgx).differentiableAt hg
  rw [partialDeriv_mul i hf hd, partialDeriv_signedOrAbsRpow_comp i hg hgx]

private lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

private lemma analyticOnNhd_fin2 {f0 f1 : (Fin 2 → ℝ) → ℝ}
    (h0 : ∀ x, AnalyticAt ℝ f0 x) (h1 : ∀ x, AnalyticAt ℝ f1 x) :
    AnalyticOnNhd ℝ (fun x ↦ ![f0 x, f1 x]) Set.univ := fun x _ ↦
  AnalyticAt.pi fun i ↦ by fin_cases i <;> [exact h0 x; exact h1 x]

private lemma grad_eq_of_partialDeriv2 {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ} {a b : ℝ}
    (h0 : partialDeriv 0 f x = a) (h1 : partialDeriv 1 f x = b) : grad f x = ![a, b] := by
  ext k; rw [grad_apply]; revert k; rw [Fin.forall_fin_two]; exact ⟨h0, h1⟩

private lemma isFullMeasureOpenOn_ne_zero_fin2 {f : (Fin 2 → ℝ) → ℝ}
    (hf : AnalyticOnNhd ℝ f Set.univ) (hne : ∃ x, f x ≠ 0) :
    IsFullMeasureOpenOn {x : Fin 2 → ℝ | f x ≠ 0} Set.univ := by
  refine ⟨isOpen_ne.preimage (continuous_iff_continuousAt.mpr fun x ↦
    (hf x (mem_univ x)).continuousAt), subset_univ _, ?_⟩
  have hdiff : Set.univ \ {x : Fin 2 → ℝ | f x ≠ 0} = {x ∈ Set.univ | f x = 0} := by ext x; simp
  rw [hdiff]; obtain ⟨x₀, hx₀⟩ := hne
  exact hf.volume_setOf_eq_zero_pi isPreconnected_univ ⟨x₀, mem_univ x₀, hx₀⟩

private lemma preservesDimensionOn_of_det_fin2 {Φ : (Fin 2 → ℝ) → Fin 2 → ℝ}
    {d : (Fin 2 → ℝ) → ℝ} (hΦ : AnalyticOnNhd ℝ Φ Set.univ)
    (hd_an : AnalyticOnNhd ℝ d Set.univ) (hd_ne : ∃ x, d x ≠ 0)
    (hdet : ∀ x, (coordJacobianMatrix Φ x).det = d x) : PreservesDimensionOn Φ Set.univ :=
  preservesDimensionOn_of_det_coordJacobianMatrix_ne_zero le_top
    (hΦ.contDiffOn isOpen_univ.uniqueDiffOn) (isFullMeasureOpenOn_ne_zero_fin2 hd_an hd_ne)
    fun x hx ↦ by rw [hdet x]; exact hx

private lemma adjugate_two_mulVec_of_ite
    {Φ G F : (Fin 2 → ℝ) → Fin 2 → ℝ} {d00 d01 d10 d11 : (Fin 2 → ℝ) → ℝ}
    (h0 : ∀ j x, partialDeriv j (fun y ↦ Φ y 0) x = if j = 0 then d00 x else d01 x)
    (h1 : ∀ j x, partialDeriv j (fun y ↦ Φ y 1) x = if j = 0 then d10 x else d11 x)
    (hc : ∀ x, d11 x * G (Φ x) 0 - d01 x * G (Φ x) 1 = F x 0 ∧
      -(d10 x * G (Φ x) 0) + d00 x * G (Φ x) 1 = F x 1) (x : Fin 2 → ℝ) :
    (coordJacobianMatrix Φ x).adjugate *ᵥ G (Φ x) = F x := by
  rw [adjugate_coordJacobianMatrix_two_mulVec, h0 0 x, h0 1 x, h1 0 x, h1 1 x]
  simp only [↓reduceIte, fin2_one_ne_zero]; ext i; revert i; rw [Fin.forall_fin_two]; exact hc x

private lemma det_two_of_ite
    {Φ : (Fin 2 → ℝ) → Fin 2 → ℝ} {d00 d01 d10 d11 : (Fin 2 → ℝ) → ℝ}
    (h0 : ∀ j x, partialDeriv j (fun y ↦ Φ y 0) x = if j = 0 then d00 x else d01 x)
    (h1 : ∀ j x, partialDeriv j (fun y ↦ Φ y 1) x = if j = 0 then d10 x else d11 x)
    (x : Fin 2 → ℝ) : (coordJacobianMatrix Φ x).det = d00 x * d11 x - d01 x * d10 x := by
  rw [Matrix.det_fin_two, coordJacobianMatrix_apply, coordJacobianMatrix_apply,
    coordJacobianMatrix_apply, coordJacobianMatrix_apply, h0 0 x, h0 1 x, h1 0 x, h1 1 x]
  simp only [↓reduceIte, fin2_one_ne_zero]

private lemma dotProduct_grad_eq_zero_of_fullMeasureOpen_fin2
    {F : (Fin 2 → ℝ) → Fin 2 → ℝ} {I : (Fin 2 → ℝ) → ℝ} {W : Set (Fin 2 → ℝ)}
    (hI : ContDiff ℝ 1 I) (hF : Continuous F) (hW : IsFullMeasureOpenOn W Set.univ)
    (horth : ∀ x ∈ W, dotProduct (grad I x) (F x) = 0) (x : Fin 2 → ℝ) :
    dotProduct (grad I x) (F x) = 0 := by
  have hgrad : Continuous (grad I) := continuous_pi fun i ↦
    ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ)) :
      ((Fin 2 → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ).continuous).comp (hI.continuous_fderiv one_ne_zero)
  have hcont : Continuous (fun y : Fin 2 → ℝ ↦ dotProduct (grad I y) (F y)) := by
    simp only [dotProduct, Fin.sum_univ_two]
    exact (((continuous_apply 0).comp hgrad).mul ((continuous_apply 0).comp hF)).add
      (((continuous_apply 1).comp hgrad).mul ((continuous_apply 1).comp hF))
  have hcl : Set.univ ⊆ closure W := fun y _ ↦ mem_closure_iff.mpr fun U hUo hyU ↦ by
    by_contra hdisj
    have hsub : U ⊆ Set.univ \ W := fun z hzU ↦ ⟨mem_univ z, fun hzW ↦ hdisj ⟨z, hzU, hzW⟩⟩
    exact (hUo.measure_pos volume ⟨y, hyU⟩).ne' (measure_mono_null hsub hW.measure_diff_eq_zero)
  exact (isClosed_eq hcont continuous_const).closure_subset_iff.mpr horth (hcl (mem_univ x))

private lemma firstIntegralAndCI_univ_fin2 {k : ℕ} (hk : 1 ≤ k)
    {G : (Fin 2 → ℝ) → Fin 2 → ℝ} {I : (Fin 2 → ℝ) → ℝ} {W : Set (Fin 2 → ℝ)}
    (hI : ContDiff ℝ k I) (hG : Continuous G) (hW : IsFullMeasureOpenOn W Set.univ)
    (hgrad : ∀ u ∈ W, grad I u ≠ 0) (horthW : ∀ u ∈ W, dotProduct (grad I u) (G u) = 0) :
    IsFirstIntegralOn k G I Set.univ ∧ IsCompletelyIntegrableOn k G Set.univ := by
  have hk' : (1 : ℕ∞ω) ≤ (k : ℕ∞ω) := by exact_mod_cast hk
  have horth : ∀ u ∈ Set.univ, dotProduct (grad I u) (G u) = 0 := fun u _ ↦
    dotProduct_grad_eq_zero_of_fullMeasureOpen_fin2 (hI.of_le (by exact_mod_cast hk)) hG hW horthW u
  have hind : IsFunctionallyIndependentOn (fun _ : Fin 1 ↦ I) Set.univ :=
    isFunctionallyIndependentOn_pi_fin_one_iff.mpr ⟨W, hW, hgrad⟩
  exact ⟨isFirstIntegralOn_pi_iff.mpr
      ⟨hk', hI.contDiffOn, hind.isLocallyNonconstantOn isOpen_univ 0, horth⟩,
    isCompletelyIntegrableOn_fin_two_of_grad_ne_zero hk' hI.contDiffOn isOpen_univ hW hgrad horth⟩

private lemma pullbackFirstIntegralAndCI_univ_fin2 {k : ℕ} (hk : 1 ≤ k)
    {G F : (Fin 2 → ℝ) → Fin 2 → ℝ} {Φ : (Fin 2 → ℝ) → Fin 2 → ℝ} (I H : (Fin 2 → ℝ) → ℝ)
    (hG : IsFirstIntegralOn k G I Set.univ ∧ IsCompletelyIntegrableOn k G Set.univ)
    (hΦ_an : AnalyticOnNhd ℝ Φ Set.univ) (hΦ_pres : PreservesDimensionOn Φ Set.univ)
    (hadj : ∀ x, (coordJacobianMatrix Φ x).adjugate *ᵥ G (Φ x) = F x) (hcomp : I ∘ Φ = H) :
    IsFirstIntegralOn k F H Set.univ ∧ IsCompletelyIntegrableOn k F Set.univ := by
  have hk' : (1 : ℕ∞ω) ≤ (k : ℕ∞ω) := by exact_mod_cast hk
  refine ⟨?_, isCompletelyIntegrableOn_adjugate_of_analytic (R := fun _ ↦ (1 : ℝ)) hk'
    isOpen_univ isOpen_univ hG.2 hΦ_an hΦ_pres (mapsTo_univ _ _)
    fun x _ ↦ by simpa only [one_smul] using (hadj x).symm⟩
  rw [← hcomp]
  exact isFirstIntegralOn_comp_adjugate (R := fun _ ↦ (1 : ℝ)) isOpen_univ isOpen_univ hG.1
    ((hΦ_an.contDiffOn isOpen_univ.uniqueDiffOn).of_le le_top) hΦ_pres (mapsTo_univ _ _)
    fun x _ ↦ by simpa only [one_smul] using (hadj x).symm

end Helpers

/-! ### Example 3: Degenerate global center with `C^k` first integral -/

section Example3

/-- Irrational parameter `a = √2 + k` in Example 3. -/
@[expose, nolint defsWithUnderscore] noncomputable def ex3Param (k : ℕ) : ℝ := Real.sqrt 2 + (k : ℝ)
theorem ex3Param_def (k : ℕ) : ex3Param k = Real.sqrt 2 + (k : ℝ) := rfl

/-- For every `k : ℕ`, `0 < ex3Param k`. -/
theorem ex3Param_pos (k : ℕ) : 0 < ex3Param k :=
  add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by norm_num)) (Nat.cast_nonneg k)

/-- For every `k : ℕ`, `ex3Param k` is irrational. -/
theorem irrational_ex3Param (k : ℕ) : Irrational (ex3Param k) := by
  simpa [ex3Param_def] using irrational_sqrt_two.add_natCast k

/-- Linear reduced vector field `G_k(u, v) = ((a + 3) u + 2 a v, -2 a u - (4 a - 3) v)` for
Example 3. -/
@[expose, nolint defsWithUnderscore] noncomputable def ex3G (k : ℕ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(ex3Param k + 3) * u 0 + 2 * ex3Param k * u 1,
    -2 * ex3Param k * u 0 - (4 * ex3Param k - 3) * u 1]
theorem ex3G_def (k : ℕ) (u : Fin 2 → ℝ) : ex3G k u =
    ![(ex3Param k + 3) * u 0 + 2 * ex3Param k * u 1,
      -2 * ex3Param k * u 0 - (4 * ex3Param k - 3) * u 1] := rfl
@[simp, grind =] theorem ex3G_apply (k : ℕ) (u : Fin 2 → ℝ) (i : Fin 2) : ex3G k u i =
    ![(ex3Param k + 3) * u 0 + 2 * ex3Param k * u 1,
      -2 * ex3Param k * u 0 - (4 * ex3Param k - 3) * u 1] i := rfl

/-- Squaring map `Φ(x, y) = (x^2, y^2)` for Example 3. -/
@[expose, nolint defsWithUnderscore] def ex3Phi (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![x 0 ^ 2, x 1 ^ 2]
theorem ex3Phi_def (x : Fin 2 → ℝ) : ex3Phi x = ![x 0 ^ 2, x 1 ^ 2] := rfl
@[simp, grind =] theorem ex3Phi_apply (x : Fin 2 → ℝ) (i : Fin 2) :
    ex3Phi x i = ![x 0 ^ 2, x 1 ^ 2] i := rfl

/-- Cubic planar vector field in Example 3. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ex3Field (k : ℕ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![2 * (ex3Param k + 3) * x 0 ^ 2 * x 1 + 4 * ex3Param k * x 1 ^ 3,
    -4 * ex3Param k * x 0 ^ 3 - 2 * (4 * ex3Param k - 3) * x 0 * x 1 ^ 2]
theorem ex3Field_def (k : ℕ) (x : Fin 2 → ℝ) : ex3Field k x =
    ![2 * (ex3Param k + 3) * x 0 ^ 2 * x 1 + 4 * ex3Param k * x 1 ^ 3,
      -4 * ex3Param k * x 0 ^ 3 - 2 * (4 * ex3Param k - 3) * x 0 * x 1 ^ 2] := rfl
@[simp, grind =] theorem ex3Field_apply (k : ℕ) (x : Fin 2 → ℝ) (i : Fin 2) : ex3Field k x i =
    ![2 * (ex3Param k + 3) * x 0 ^ 2 * x 1 + 4 * ex3Param k * x 1 ^ 3,
      -4 * ex3Param k * x 0 ^ 3 - 2 * (4 * ex3Param k - 3) * x 0 * x 1 ^ 2] i := rfl

/-- `C^k` first integral `I(u, v) = (u + 2 v) (2 u + v)^(a - 1)` of `ex3G k`. -/
@[expose, nolint defsWithUnderscore] noncomputable def ex3I (k : ℕ) (u : Fin 2 → ℝ) : ℝ :=
  (u 0 + 2 * u 1) * signedOrAbsRpow (ex3Param k - 1) (2 * u 0 + u 1)
theorem ex3I_def (k : ℕ) (u : Fin 2 → ℝ) :
    ex3I k u = (u 0 + 2 * u 1) * signedOrAbsRpow (ex3Param k - 1) (2 * u 0 + u 1) := rfl
@[simp, grind =] theorem ex3I_apply (k : ℕ) (u : Fin 2 → ℝ) :
    ex3I k u = (u 0 + 2 * u 1) * signedOrAbsRpow (ex3Param k - 1) (2 * u 0 + u 1) := rfl

/-- `C^k` first integral `H(x, y) = (x^2 + 2 y^2) (2 x^2 + y^2)^(a - 1)` of `ex3Field k`. -/
@[expose, nolint defsWithUnderscore] noncomputable def ex3H (k : ℕ) (x : Fin 2 → ℝ) : ℝ :=
  (x 0 ^ 2 + 2 * x 1 ^ 2) * signedOrAbsRpow (ex3Param k - 1) (2 * x 0 ^ 2 + x 1 ^ 2)
theorem ex3H_def (k : ℕ) (x : Fin 2 → ℝ) : ex3H k x =
    (x 0 ^ 2 + 2 * x 1 ^ 2) * signedOrAbsRpow (ex3Param k - 1) (2 * x 0 ^ 2 + x 1 ^ 2) := rfl
@[simp, grind =] theorem ex3H_apply (k : ℕ) (x : Fin 2 → ℝ) : ex3H k x =
    (x 0 ^ 2 + 2 * x 1 ^ 2) * signedOrAbsRpow (ex3Param k - 1) (2 * x 0 ^ 2 + x 1 ^ 2) := rfl

private lemma partialDeriv_ex3Phi_0 (j : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv j (fun y ↦ ex3Phi y 0) x = if j = 0 then 2 * x 0 else 0 := by
  have hfun : (fun y ↦ ex3Phi y 0) = fun y ↦ y 0 ^ 2 := rfl
  rw [hfun, partialDeriv_pow_two2 j (by fun_prop)]; revert j; rw [Fin.forall_fin_two]
  simp only [partialDeriv_coord2, ↓reduceIte, fin2_one_ne_zero]; constructor <;> ring

private lemma partialDeriv_ex3Phi_1 (j : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv j (fun y ↦ ex3Phi y 1) x = if j = 0 then 0 else 2 * x 1 := by
  have hfun : (fun y ↦ ex3Phi y 1) = fun y ↦ y 1 ^ 2 := rfl
  rw [hfun, partialDeriv_pow_two2 j (by fun_prop)]; revert j; rw [Fin.forall_fin_two]
  simp only [partialDeriv_coord2, ↓reduceIte, fin2_one_ne_zero, fin2_one_ne_zero.symm]
  constructor <;> ring

/-- Exact adjugate pullback identity for Example 3. -/
theorem adjugate_ex3Phi_mulVec (k : ℕ) (x : Fin 2 → ℝ) :
    (coordJacobianMatrix ex3Phi x).adjugate *ᵥ ex3G k (ex3Phi x) = ex3Field k x :=
  adjugate_two_mulVec_of_ite partialDeriv_ex3Phi_0 partialDeriv_ex3Phi_1
    (fun y ↦ by simp; constructor <;> ring) x

/-- Explicit Jacobian determinant `det(D(ex3Phi)(x)) = 4 * x 0 * x 1` for Example 3. -/
theorem det_coordJacobianMatrix_ex3Phi (x : Fin 2 → ℝ) :
    (coordJacobianMatrix ex3Phi x).det = 4 * x 0 * x 1 := by
  rw [det_two_of_ite partialDeriv_ex3Phi_0 partialDeriv_ex3Phi_1]; ring

private lemma analyticOnNhd_ex3Phi : AnalyticOnNhd ℝ ex3Phi Set.univ :=
  analyticOnNhd_fin2 (fun x ↦ (analyticAt_coord2 0 x).pow 2)
    fun x ↦ (analyticAt_coord2 1 x).pow 2

/-- The map `ex3Phi` preserves dimension on `Set.univ`. -/
theorem preservesDimensionOn_ex3Phi : PreservesDimensionOn ex3Phi Set.univ :=
  preservesDimensionOn_of_det_fin2 analyticOnNhd_ex3Phi
    (fun x _ ↦ (analyticAt_const.mul (analyticAt_coord2 0 x)).mul (analyticAt_coord2 1 x))
    ⟨![1, 1], by norm_num⟩ det_coordJacobianMatrix_ex3Phi

/-- The origin `0` is the unique equilibrium of `ex3Field k` in `ℝ²`. -/
theorem ex3Field_eq_zero_iff (k : ℕ) (x : Fin 2 → ℝ) : ex3Field k x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; ext i; fin_cases i <;> simp⟩
  have ha : 0 < ex3Param k := ex3Param_pos k
  have h0 := congrFun h 0; have h1 := congrFun h 1
  simp only [ex3Field_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
  have hfac0 : 2 * x 1 * ((ex3Param k + 3) * x 0 ^ 2 + 2 * ex3Param k * x 1 ^ 2) = 0 := by linarith
  rcases mul_eq_zero.mp hfac0 with h2y | hq
  · have hy : x 1 = 0 := (mul_eq_zero.mp h2y).resolve_left two_ne_zero
    rw [hy] at h1
    have hx : x 0 = 0 := eq_zero_of_pow_eq_zero
      ((mul_eq_zero.mp (by linarith : (-4 * ex3Param k) * x 0 ^ 3 = 0)).resolve_left (by linarith))
    ext i; fin_cases i <;> assumption
  · have ht1 : 0 ≤ (ex3Param k + 3) * x 0 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have ht2 : 0 ≤ 2 * ex3Param k * x 1 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hx : x 0 = 0 := sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (by linarith : (ex3Param k + 3) * x 0 ^ 2 = 0)).resolve_left (by linarith))
    have hy : x 1 = 0 := sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (by linarith : 2 * ex3Param k * x 1 ^ 2 = 0)).resolve_left (by linarith))
    ext i; fin_cases i <;> assumption

private lemma one_add_natCast_lt_ex3Param (k : ℕ) : 1 + (k : ℝ) < ex3Param k := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  rw [ex3Param_def]; linarith

/-- For every `k : ℕ`, `ex3I k` is `C^k` on `ℝ²`. -/
theorem contDiff_ex3I (k : ℕ) : ContDiff ℝ k (ex3I k) :=
  ((contDiff_coord2 k 0).add (contDiff_const.mul (contDiff_coord2 k 1))).mul
    ((contDiff_signedOrAbsRpow_of_le (by linarith [one_add_natCast_lt_ex3Param k])).comp
      ((contDiff_const.mul (contDiff_coord2 k 0)).add (contDiff_coord2 k 1)))

/-- For every `k : ℕ`, `ex3H k` is `C^k` on `ℝ²`. -/
theorem contDiff_ex3H (k : ℕ) : ContDiff ℝ k (ex3H k) :=
  ((contDiff_coord2_pow k 0 2).add (contDiff_const.mul (contDiff_coord2_pow k 1 2))).mul
    ((contDiff_signedOrAbsRpow_of_le (by linarith [one_add_natCast_lt_ex3Param k])).comp
      ((contDiff_const.mul (contDiff_coord2_pow k 0 2)).add (contDiff_coord2_pow k 1 2)))

private lemma grad_ex3I_of_ne {k : ℕ} {u : Fin 2 → ℝ} (hu : 2 * u 0 + u 1 ≠ 0) :
    grad (ex3I k) u =
      ![signedOrAbsRpow (ex3Param k - 1) (2 * u 0 + u 1) *
          (2 * ex3Param k * u 0 + (4 * ex3Param k - 3) * u 1) / (2 * u 0 + u 1),
        signedOrAbsRpow (ex3Param k - 1) (2 * u 0 + u 1) *
          ((ex3Param k + 3) * u 0 + 2 * ex3Param k * u 1) / (2 * u 0 + u 1)] := by
  have hfun : ex3I k =
      fun v ↦ (v 0 + 2 * v 1) * signedOrAbsRpow (ex3Param k - 1) (2 * v 0 + v 1) := rfl
  rw [hfun]; refine grad_eq_of_partialDeriv2 ?_ ?_
  · rw [partialDeriv_mul_signedOrAbsRpow 0 (by fun_prop) (by fun_prop) hu,
      partialDeriv_add 0 (by fun_prop) (by fun_prop),
      partialDeriv_add 0 (by fun_prop) (by fun_prop),
      partialDeriv_const_mul, partialDeriv_const_mul, partialDeriv_coord2, partialDeriv_coord2]
    simp only [↓reduceIte, fin2_one_ne_zero.symm]; field_simp [hu]; ring
  · rw [partialDeriv_mul_signedOrAbsRpow 1 (by fun_prop) (by fun_prop) hu,
      partialDeriv_add 1 (by fun_prop) (by fun_prop),
      partialDeriv_add 1 (by fun_prop) (by fun_prop),
      partialDeriv_const_mul, partialDeriv_const_mul, partialDeriv_coord2, partialDeriv_coord2]
    simp only [↓reduceIte, fin2_one_ne_zero]; field_simp [hu]; ring

private lemma ex3G_integrability_aux {k : ℕ} (hk : 1 ≤ k) :
    IsFirstIntegralOn k (ex3G k) (ex3I k) Set.univ ∧
      IsCompletelyIntegrableOn k (ex3G k) Set.univ := by
  refine firstIntegralAndCI_univ_fin2 hk (contDiff_ex3I k) (by unfold ex3G; fun_prop)
    (isFullMeasureOpenOn_ne_zero_fin2
      (fun u _ ↦ (analyticAt_const.mul (analyticAt_coord2 0 u)).add (analyticAt_coord2 1 u))
      ⟨![1, 0], by norm_num⟩)
    (fun u (hu : 2 * u 0 + u 1 ≠ 0) h ↦ ?_) (fun v (hv : 2 * v 0 + v 1 ≠ 0) ↦ ?_)
  · have h0 := congrFun h 0; have h1 := congrFun h 1
    rw [grad_ex3I_of_ne hu] at h0 h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply,
      div_eq_zero_iff, mul_eq_zero, signedOrAbsRpow_ne_zero hu, hu, false_or, or_false] at h0 h1
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have ha : 1 < ex3Param k := by linarith [one_add_natCast_lt_ex3Param k]
    have hu0 : (9 * (1 - ex3Param k)) * u 0 = 0 := by
      linear_combination 2 * ex3Param k * h0 - (4 * ex3Param k - 3) * h1
    have hu0_eq : u 0 = 0 := (mul_eq_zero.mp hu0).resolve_left (by linarith)
    rw [hu0_eq] at h1
    have hu1_eq : u 1 = 0 :=
      (mul_eq_zero.mp (by linarith : (2 * ex3Param k) * u 1 = 0)).resolve_left (by linarith)
    exact hu (by rw [hu0_eq, hu1_eq]; norm_num)
  · simp only [grad_ex3I_of_ne hv, ex3G_def, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hv]; ring

/-- For `1 ≤ k`, `ex3I k` is a global `C^k` first integral of `ex3G k` on `ℝ²`. -/
theorem ex3G_firstIntegralOn_univ {k : ℕ} (hk : 1 ≤ k) :
    IsFirstIntegralOn k (ex3G k) (ex3I k) Set.univ := (ex3G_integrability_aux hk).1

/-- For `1 ≤ k`, `ex3G k` is `C^k` completely integrable on `ℝ²`. -/
theorem ex3G_completelyIntegrableOn_univ {k : ℕ} (hk : 1 ≤ k) :
    IsCompletelyIntegrableOn k (ex3G k) Set.univ := (ex3G_integrability_aux hk).2

private lemma ex3Field_integrability_aux {k : ℕ} (hk : 1 ≤ k) :
    IsFirstIntegralOn k (ex3Field k) (ex3H k) Set.univ ∧
      IsCompletelyIntegrableOn k (ex3Field k) Set.univ :=
  pullbackFirstIntegralAndCI_univ_fin2 hk (ex3I k) (ex3H k) (ex3G_integrability_aux hk)
    analyticOnNhd_ex3Phi preservesDimensionOn_ex3Phi (adjugate_ex3Phi_mulVec k)
    (by ext x; simp [ex3I, ex3Phi, ex3H])

/-- For `1 ≤ k`, `ex3H k` is a global `C^k` first integral of `ex3Field k` on `ℝ²`. -/
theorem ex3Field_firstIntegralOn_univ {k : ℕ} (hk : 1 ≤ k) :
    IsFirstIntegralOn k (ex3Field k) (ex3H k) Set.univ := (ex3Field_integrability_aux hk).1

/-- For `1 ≤ k`, `ex3Field k` is `C^k` completely integrable on `ℝ²`. -/
theorem ex3Field_completelyIntegrableOn_univ {k : ℕ} (hk : 1 ≤ k) :
    IsCompletelyIntegrableOn k (ex3Field k) Set.univ := (ex3Field_integrability_aux hk).2

end Example3

/-! ### Example 6: Four-parameter planar Lotka–Volterra family -/

section Example6

/-- Four-parameter Lotka–Volterra vector field in Example 6. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ex6Field (a b c B : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 0 * (a * x 0 + b * x 1 + c), x 1 * ((a * b / B) * x 0 + B * x 1 - c)]
theorem ex6Field_def (a b c B : ℝ) (x : Fin 2 → ℝ) : ex6Field a b c B x =
    ![x 0 * (a * x 0 + b * x 1 + c), x 1 * ((a * b / B) * x 0 + B * x 1 - c)] := rfl
@[simp, grind =] theorem ex6Field_apply (a b c B : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    ex6Field a b c B x i =
      ![x 0 * (a * x 0 + b * x 1 + c), x 1 * ((a * b / B) * x 0 + B * x 1 - c)] i := rfl

/-- Polynomial pullback map `Φ(x, y) = (x y, y - (a / B) x)` for Example 6. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ex6Phi (a B : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 0 * x 1, x 1 - (a / B) * x 0]
theorem ex6Phi_def (a B : ℝ) (x : Fin 2 → ℝ) :
    ex6Phi a B x = ![x 0 * x 1, x 1 - (a / B) * x 0] := rfl
@[simp, grind =] theorem ex6Phi_apply (a B : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    ex6Phi a B x i = ![x 0 * x 1, x 1 - (a / B) * x 0] i := rfl

/-- Linear reduced vector field `G(u, v) = ((b + B) u, B v - c)` for Example 6. -/
@[expose, nolint defsWithUnderscore]
def ex6G (b c B : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ := ![(b + B) * u 0, B * u 1 - c]
theorem ex6G_def (b c B : ℝ) (u : Fin 2 → ℝ) : ex6G b c B u = ![(b + B) * u 0, B * u 1 - c] := rfl
@[simp, grind =] theorem ex6G_apply (b c B : ℝ) (u : Fin 2 → ℝ) (i : Fin 2) :
    ex6G b c B u i = ![(b + B) * u 0, B * u 1 - c] i := rfl

/-- Explicit local `C^ω` first integral `I(u, v) = u (B v - c)^(-(b + B)/B)` of `ex6G`. -/
@[expose, nolint defsWithUnderscore] noncomputable def ex6I (b c B : ℝ) (u : Fin 2 → ℝ) : ℝ :=
  u 0 * signedOrAbsRpow (-(b + B) / B) (B * u 1 - c)
theorem ex6I_def (b c B : ℝ) (u : Fin 2 → ℝ) :
    ex6I b c B u = u 0 * signedOrAbsRpow (-(b + B) / B) (B * u 1 - c) := rfl
@[simp, grind =] theorem ex6I_apply (b c B : ℝ) (u : Fin 2 → ℝ) :
    ex6I b c B u = u 0 * signedOrAbsRpow (-(b + B) / B) (B * u 1 - c) := rfl

/-- Explicit local `C^ω` first integral `H(x, y) = x y (B y - a x - c)^(-(b + B)/B)` of
`ex6Field`. -/
@[expose, nolint defsWithUnderscore] noncomputable def ex6H (a b c B : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  x 0 * x 1 * signedOrAbsRpow (-(b + B) / B) (B * x 1 - a * x 0 - c)
theorem ex6H_def (a b c B : ℝ) (x : Fin 2 → ℝ) :
    ex6H a b c B x = x 0 * x 1 * signedOrAbsRpow (-(b + B) / B) (B * x 1 - a * x 0 - c) := rfl
@[simp, grind =] theorem ex6H_apply (a b c B : ℝ) (x : Fin 2 → ℝ) :
    ex6H a b c B x = x 0 * x 1 * signedOrAbsRpow (-(b + B) / B) (B * x 1 - a * x 0 - c) := rfl

/-- Polynomial first integral `H_{p, q}(x, y) = (x y)^q (B y - a x - c)^p` for Example 6. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ex6PolyH (a B c : ℝ) (p q : ℕ) : MvPolynomial (Fin 2) ℝ :=
  (MvPolynomial.X 0 * MvPolynomial.X 1) ^ q *
    (MvPolynomial.C B * MvPolynomial.X 1 - MvPolynomial.C a * MvPolynomial.X 0 -
      MvPolynomial.C c) ^ p
theorem ex6PolyH_def (a B c : ℝ) (p q : ℕ) : ex6PolyH a B c p q =
    (MvPolynomial.X 0 * MvPolynomial.X 1) ^ q *
      (MvPolynomial.C B * MvPolynomial.X 1 - MvPolynomial.C a * MvPolynomial.X 0 -
        MvPolynomial.C c) ^ p := rfl
@[simp, grind =] theorem eval_ex6PolyH (a B c : ℝ) (p q : ℕ) (x : Fin 2 → ℝ) :
    MvPolynomial.eval x (ex6PolyH a B c p q) = (x 0 * x 1) ^ q * (B * x 1 - a * x 0 - c) ^ p := by
  simp [ex6PolyH_def]

private lemma partialDeriv_ex6Phi_0 (a B : ℝ) (j : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv j (fun y ↦ ex6Phi a B y 0) x = if j = 0 then x 1 else x 0 := by
  have hfun : (fun y ↦ ex6Phi a B y 0) = fun y ↦ y 0 * y 1 := rfl
  rw [hfun, partialDeriv_mul j (by fun_prop) (by fun_prop)]; revert j; rw [Fin.forall_fin_two]
  simp only [partialDeriv_coord2, ↓reduceIte, fin2_one_ne_zero, fin2_one_ne_zero.symm]
  constructor <;> ring

private lemma partialDeriv_ex6Phi_1 (a B : ℝ) (j : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv j (fun y ↦ ex6Phi a B y 1) x = if j = 0 then -(a / B) else 1 := by
  have hfun : (fun y ↦ ex6Phi a B y 1) = fun y ↦ y 1 - (a / B) * y 0 := rfl
  rw [hfun, partialDeriv_sub j (by fun_prop) (by fun_prop), partialDeriv_const_mul]
  revert j; rw [Fin.forall_fin_two]
  simp only [partialDeriv_coord2, ↓reduceIte, fin2_one_ne_zero, fin2_one_ne_zero.symm]
  constructor <;> ring

/-- Exact adjugate pullback identity for Example 6 when `B ≠ 0`. -/
theorem adjugate_ex6Phi_mulVec {a b c B : ℝ} (hB : B ≠ 0) (x : Fin 2 → ℝ) :
    (coordJacobianMatrix (ex6Phi a B) x).adjugate *ᵥ ex6G b c B (ex6Phi a B x) =
      ex6Field a b c B x :=
  adjugate_two_mulVec_of_ite (partialDeriv_ex6Phi_0 a B) (partialDeriv_ex6Phi_1 a B)
    (fun y ↦ by
      simp only [ex6G_apply, ex6Phi_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_mul, ex6Field_apply, neg_mul, neg_neg]
      constructor <;> (field_simp [hB]; ring)) x

/-- Explicit Jacobian determinant `det(D(ex6Phi a B)(x)) = x 1 + (a / B) * x 0` for Example 6. -/
theorem det_coordJacobianMatrix_ex6Phi (a B : ℝ) (x : Fin 2 → ℝ) :
    (coordJacobianMatrix (ex6Phi a B) x).det = x 1 + (a / B) * x 0 := by
  rw [det_two_of_ite (partialDeriv_ex6Phi_0 a B) (partialDeriv_ex6Phi_1 a B)]; ring

private lemma analyticOnNhd_ex6Phi (a B : ℝ) : AnalyticOnNhd ℝ (ex6Phi a B) Set.univ :=
  analyticOnNhd_fin2 (fun x ↦ (analyticAt_coord2 0 x).mul (analyticAt_coord2 1 x))
    fun x ↦ (analyticAt_coord2 1 x).sub (analyticAt_const.mul (analyticAt_coord2 0 x))

/-- The map `ex6Phi a B` preserves dimension on `Set.univ`. -/
theorem preservesDimensionOn_ex6Phi (a B : ℝ) : PreservesDimensionOn (ex6Phi a B) Set.univ :=
  preservesDimensionOn_of_det_fin2 (analyticOnNhd_ex6Phi a B)
    (fun x _ ↦ (analyticAt_coord2 1 x).add (analyticAt_const.mul (analyticAt_coord2 0 x)))
    ⟨![0, 1], by norm_num⟩ (det_coordJacobianMatrix_ex6Phi a B)

/-- Local `C^ω` complete integrability at `0` of `ex6Field a b c B` when `c ≠ 0` and `B ≠ 0`. -/
theorem ex6Field_locallyCompletelyIntegrableAt_zero
    {a b c B : ℝ} (hc : c ≠ 0) (hB : B ≠ 0) :
    IsLocallyCompletelyIntegrableAt ⊤ (ex6Field a b c B) 0 := by
  have hG0 : ex6G b c B 0 ≠ 0 := fun h ↦ by
    have h1 := congrFun h 1
    simp only [ex6G_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.zero_apply, mul_zero, zero_sub, neg_eq_zero] at h1
    exact hc h1
  have hG_an : AnalyticOnNhd ℝ (ex6G b c B) Set.univ :=
    analyticOnNhd_fin2 (fun u ↦ analyticAt_const.mul (analyticAt_coord2 0 u))
      fun u ↦ (analyticAt_const.mul (analyticAt_coord2 1 u)).sub analyticAt_const
  exact isLocallyCompletelyIntegrableAt_adjugate_of_analytic (R := fun _ ↦ (1 : ℝ)) le_top
    isOpen_univ isOpen_univ (mem_univ 0) (mem_univ 0) (by ext i; fin_cases i <;> simp) hG0
    (hG_an.contDiffOn isOpen_univ.uniqueDiffOn) (analyticOnNhd_ex6Phi a B)
    (preservesDimensionOn_ex6Phi a B)
    fun x _ ↦ by simpa only [one_smul] using (adjugate_ex6Phi_mulVec (a := a) (c := c) hB x).symm

/-- `ex6I b c B` is a `C^ω` first integral of `ex6G b c B` on `{u | B * u 1 - c ≠ 0}`. -/
theorem ex6G_firstIntegralOn {b c B : ℝ} (hB : B ≠ 0) :
    IsFirstIntegralOn ⊤ (ex6G b c B) (ex6I b c B) {u : Fin 2 → ℝ | B * u 1 - c ≠ 0} := by
  let Ω' : Set (Fin 2 → ℝ) := {u | B * u 1 - c ≠ 0}
  have hΩ' : IsOpen Ω' :=
    isOpen_ne.preimage ((continuous_const.mul (continuous_apply 1)).sub continuous_const)
  have hAn : AnalyticOnNhd ℝ (ex6I b c B) Ω' := fun u hu ↦
    (analyticAt_coord2 0 u).mul (AnalyticAt.comp (f := fun v : Fin 2 → ℝ ↦ B * v 1 - c)
      (analyticAt_signedOrAbsRpow_of_ne hu)
      ((analyticAt_const.mul (analyticAt_coord2 1 u)).sub analyticAt_const))
  have hfun : ex6I b c B = fun v ↦ v 0 * signedOrAbsRpow (-(b + B) / B) (B * v 1 - c) := rfl
  have hgrad : ∀ u ∈ Ω', grad (ex6I b c B) u =
      ![signedOrAbsRpow (-(b + B) / B) (B * u 1 - c),
        -(b + B) * u 0 * signedOrAbsRpow (-(b + B) / B) (B * u 1 - c) / (B * u 1 - c)] := by
    intro u hu; rw [hfun]; refine grad_eq_of_partialDeriv2 ?_ ?_
    · rw [partialDeriv_mul_signedOrAbsRpow 0 (by fun_prop) (by fun_prop) hu,
        partialDeriv_sub 0 (by fun_prop) (by fun_prop), partialDeriv_const,
        partialDeriv_const_mul, partialDeriv_coord2, partialDeriv_coord2]
      simp only [↓reduceIte, fin2_one_ne_zero.symm]; ring
    · rw [partialDeriv_mul_signedOrAbsRpow 1 (by fun_prop) (by fun_prop) hu,
        partialDeriv_sub 1 (by fun_prop) (by fun_prop), partialDeriv_const,
        partialDeriv_const_mul, partialDeriv_coord2, partialDeriv_coord2]
      simp only [↓reduceIte, fin2_one_ne_zero]; field_simp [hB, hu]; ring
  refine isFirstIntegralOn_pi_iff.mpr ⟨le_top, hAn.contDiffOn hΩ'.uniqueDiffOn,
    isLocallyNonconstantOn_of_grad_ne_zero_dense subset_closure fun u hu hzero ↦ ?_,
    fun u hu ↦ ?_⟩
  · have h0 := congrFun hzero 0; rw [hgrad u hu] at h0
    simp only [Matrix.cons_val_zero, Pi.zero_apply] at h0; exact signedOrAbsRpow_ne_zero hu h0
  · simp only [hgrad u hu, ex6G_def, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    calc _ = signedOrAbsRpow (-(b + B) / B) (B * u 1 - c) * u 0 *
            ((b + B) - (b + B) * ((B * u 1 - c) / (B * u 1 - c))) := by ring
      _ = 0 := by rw [div_self hu]; ring

/-- `ex6H a b c B` is a `C^ω` first integral of `ex6Field a b c B` on
`{x | B * x 1 - a * x 0 - c ≠ 0}`. -/
theorem ex6Field_firstIntegralOn {a b c B : ℝ} (hB : B ≠ 0) :
    IsFirstIntegralOn ⊤ (ex6Field a b c B) (ex6H a b c B)
      {x : Fin 2 → ℝ | B * x 1 - a * x 0 - c ≠ 0} := by
  let Ω : Set (Fin 2 → ℝ) := {x | B * x 1 - a * x 0 - c ≠ 0}
  let Ω' : Set (Fin 2 → ℝ) := {u | B * u 1 - c ≠ 0}
  have hΩ : IsOpen Ω := isOpen_ne.preimage
    (((continuous_const.mul (continuous_apply 1)).sub
      (continuous_const.mul (continuous_apply 0))).sub continuous_const)
  have hΩ' : IsOpen Ω' :=
    isOpen_ne.preimage ((continuous_const.mul (continuous_apply 1)).sub continuous_const)
  have hmap : MapsTo (ex6Phi a B) Ω Ω' := fun x hx ↦ by
    change B * (x 1 - (a / B) * x 0) - c ≠ 0
    have heq : B * (x 1 - (a / B) * x 0) - c = B * x 1 - a * x 0 - c := by field_simp [hB]
    rw [heq]; exact hx
  have hcomp : IsFirstIntegralOn ⊤ (ex6Field a b c B) (ex6I b c B ∘ ex6Phi a B) Ω :=
    isFirstIntegralOn_comp_adjugate (R := fun _ ↦ (1 : ℝ)) hΩ hΩ' (ex6G_firstIntegralOn hB)
      (((analyticOnNhd_ex6Phi a B).mono (subset_univ _)).contDiffOn hΩ.uniqueDiffOn)
      ((preservesDimensionOn_ex6Phi a B).mono (subset_univ _)) hmap
      fun x _ ↦ by simpa only [one_smul] using (adjugate_ex6Phi_mulVec (a := a) (c := c) hB x).symm
  have heq_on : ∀ x ∈ Ω, (ex6I b c B ∘ ex6Phi a B) x = ex6H a b c B x := fun x _ ↦ by
    simp only [Function.comp_apply, ex6I_apply, ex6Phi_def, ex6H_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; field_simp [hB]
  rw [isFirstIntegralOn_iff] at hcomp ⊢
  refine ⟨hcomp.1, hcomp.2.1.congr fun x hx ↦ (heq_on x hx).symm,
    hcomp.2.2.1.congr heq_on, fun x hx ↦ ?_⟩
  have hev : ex6H a b c B =ᶠ[𝓝 x] ex6I b c B ∘ ex6Phi a B :=
    Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) fun y hy ↦ (heq_on y hy).symm
  rw [hev.fderiv_eq]; exact hcomp.2.2.2 x hx

/-- When `c ≠ 0` and `B ≠ 0`, `ex6H a b c B` is a local `C^ω` first integral of
`ex6Field a b c B` at `0`. -/
theorem ex6Field_locallyFirstIntegralAt_zero {a b c B : ℝ} (hc : c ≠ 0) (hB : B ≠ 0) :
    IsLocallyFirstIntegralAt ⊤ (ex6Field a b c B) (ex6H a b c B) 0 :=
  (ex6Field_firstIntegralOn hB).isLocallyFirstIntegralAt
    (isOpen_ne.preimage (((continuous_const.mul (continuous_apply 1)).sub
      (continuous_const.mul (continuous_apply 0))).sub continuous_const))
    (by simpa [neg_ne_zero] using hc)

private lemma grad_ex6PolyH (a B c : ℝ) (p q : ℕ) (x : Fin 2 → ℝ) :
    grad (fun y ↦ MvPolynomial.eval y (ex6PolyH a B c p q)) x =
      ![(q : ℝ) * (x 0 * x 1) ^ (q - 1) * x 1 * (B * x 1 - a * x 0 - c) ^ p -
          (p : ℝ) * a * (x 0 * x 1) ^ q * (B * x 1 - a * x 0 - c) ^ (p - 1),
        (q : ℝ) * (x 0 * x 1) ^ (q - 1) * x 0 * (B * x 1 - a * x 0 - c) ^ p +
          (p : ℝ) * B * (x 0 * x 1) ^ q * (B * x 1 - a * x 0 - c) ^ (p - 1)] := by
  have hfun : (fun y : Fin 2 → ℝ ↦ MvPolynomial.eval y (ex6PolyH a B c p q)) =
      fun y ↦ (y 0 * y 1) ^ q * (B * y 1 - a * y 0 - c) ^ p :=
    funext fun y ↦ eval_ex6PolyH a B c p q y
  rw [hfun]; refine grad_eq_of_partialDeriv2 ?_ ?_
  · rw [partialDeriv_mul 0 (by fun_prop) (by fun_prop),
      partialDeriv_pow2 0 (by fun_prop) q, partialDeriv_pow2 0 (by fun_prop) p,
      partialDeriv_mul 0 (by fun_prop) (by fun_prop),
      partialDeriv_sub 0 (by fun_prop) (by fun_prop),
      partialDeriv_sub 0 (by fun_prop) (by fun_prop), partialDeriv_const,
      partialDeriv_const_mul, partialDeriv_const_mul, partialDeriv_coord2, partialDeriv_coord2]
    simp only [↓reduceIte, fin2_one_ne_zero.symm]; ring
  · rw [partialDeriv_mul 1 (by fun_prop) (by fun_prop),
      partialDeriv_pow2 1 (by fun_prop) q, partialDeriv_pow2 1 (by fun_prop) p,
      partialDeriv_mul 1 (by fun_prop) (by fun_prop),
      partialDeriv_sub 1 (by fun_prop) (by fun_prop),
      partialDeriv_sub 1 (by fun_prop) (by fun_prop), partialDeriv_const,
      partialDeriv_const_mul, partialDeriv_const_mul, partialDeriv_coord2, partialDeriv_coord2]
    simp only [↓reduceIte, fin2_one_ne_zero]; ring

private lemma isFullMeasureOpenOn_ex6Poly (a B c : ℝ) (hB : B ≠ 0) :
    IsFullMeasureOpenOn {x : Fin 2 → ℝ |
      x 0 * x 1 * (B * x 1 - a * x 0 - c) * (B * x 1 + a * x 0) ≠ 0} Set.univ := by
  refine isFullMeasureOpenOn_ne_zero_fin2 (fun x _ ↦ ?_) ?_
  · exact (((analyticAt_coord2 0 x).mul (analyticAt_coord2 1 x)).mul
      (((analyticAt_const.mul (analyticAt_coord2 1 x)).sub
        (analyticAt_const.mul (analyticAt_coord2 0 x))).sub analyticAt_const)).mul
      ((analyticAt_const.mul (analyticAt_coord2 1 x)).add
        (analyticAt_const.mul (analyticAt_coord2 0 x)))
  · by_contra hall; push Not at hall
    have h1 := hall ![1, 1]; have h2 := hall ![1, 2]; have h3 := hall ![1, 3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      one_mul, mul_one, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at h1 h2 h3
    rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b <;> rcases h3 with h3a | h3b <;>
      exact hB (by linarith)

private lemma grad_ex6PolyH_ne_zero {a B c : ℝ} {p q : ℕ} (hq : q ≠ 0)
    {x : Fin 2 → ℝ} (hx : x 0 * x 1 * (B * x 1 - a * x 0 - c) * (B * x 1 + a * x 0) ≠ 0) :
    grad (fun y ↦ MvPolynomial.eval y (ex6PolyH a B c p q)) x ≠ 0 := by
  have hx0 : x 0 ≠ 0 := fun hz ↦ by simp [hz] at hx
  have hx1 : x 1 ≠ 0 := fun hz ↦ by simp [hz] at hx
  have hL : B * x 1 - a * x 0 - c ≠ 0 := fun hz ↦ by simp [hz] at hx
  have hS : B * x 1 + a * x 0 ≠ 0 := fun hz ↦ by simp [hz] at hx
  have hu : x 0 * x 1 ≠ 0 := mul_ne_zero hx0 hx1
  have huq : (x 0 * x 1) ^ (q - 1) * (x 0 * x 1) = (x 0 * x 1) ^ q := by
    conv_rhs => rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hq), pow_succ]
  intro hgrad; have h0 := congrFun hgrad 0; have h1 := congrFun hgrad 1
  rw [grad_ex6PolyH] at h0 h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Pi.zero_apply] at h0 h1
  have hpref : (x 0 * x 1) ^ q * (B * x 1 - a * x 0 - c) ^ p ≠ 0 :=
    mul_ne_zero (pow_ne_zero q hu) (pow_ne_zero p hL)
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [Nat.cast_zero, zero_mul, sub_zero, pow_zero, mul_one] at h0
    have hm0 : (x 0 * x 1) ^ q * (q : ℝ) = 0 := by
      calc _ = ((q : ℝ) * (x 0 * x 1) ^ (q - 1) * x 1) * x 0 := by rw [← huq]; ring
        _ = 0 := by rw [h0, zero_mul]
    exact (mul_eq_zero.mp hm0).elim (pow_ne_zero q hu) (Nat.cast_ne_zero.mpr hq)
  · have hppow : (B * x 1 - a * x 0 - c) ^ (p - 1) * (B * x 1 - a * x 0 - c) =
        (B * x 1 - a * x 0 - c) ^ p := by conv_rhs => rw [← Nat.sub_add_cancel hp, pow_succ]
    have hm0 : (x 0 * x 1) ^ q * (B * x 1 - a * x 0 - c) ^ p *
        ((q : ℝ) * (B * x 1 - a * x 0 - c) - (p : ℝ) * a * x 0) = 0 := by
      calc _ = ((q : ℝ) * (x 0 * x 1) ^ (q - 1) * x 1 * (B * x 1 - a * x 0 - c) ^ p -
              (p : ℝ) * a * (x 0 * x 1) ^ q * (B * x 1 - a * x 0 - c) ^ (p - 1)) *
            (x 0 * (B * x 1 - a * x 0 - c)) := by rw [← huq, ← hppow]; ring
        _ = 0 := by rw [h0, zero_mul]
    have hm1 : (x 0 * x 1) ^ q * (B * x 1 - a * x 0 - c) ^ p *
        ((q : ℝ) * (B * x 1 - a * x 0 - c) + (p : ℝ) * B * x 1) = 0 := by
      calc _ = ((q : ℝ) * (x 0 * x 1) ^ (q - 1) * x 0 * (B * x 1 - a * x 0 - c) ^ p +
              (p : ℝ) * B * (x 0 * x 1) ^ q * (B * x 1 - a * x 0 - c) ^ (p - 1)) *
            (x 1 * (B * x 1 - a * x 0 - c)) := by rw [← huq, ← hppow]; ring
        _ = 0 := by rw [h1, zero_mul]
    have hpS : (p : ℝ) * (B * x 1 + a * x 0) = 0 := by
      linear_combination (mul_eq_zero.mp hm1).resolve_left hpref -
        (mul_eq_zero.mp hm0).resolve_left hpref
    exact (mul_eq_zero.mp hpS).elim (Nat.cast_ne_zero.mpr hp.ne') hS

/-- When `b = -(p + q) B / q` with `q ≠ 0` and `B ≠ 0`, `ex6PolyH a B c p q` is a global
polynomial first integral of `ex6Field a b c B` on `ℝ²`. -/
theorem ex6Field_polynomiallyFirstIntegralOn_univ
    {a b c B : ℝ} {p q : ℕ} (hB : B ≠ 0) (hq : q ≠ 0)
    (hb : b = -((p : ℝ) + q) * B / q) :
    IsPolynomiallyFirstIntegralOn (ex6Field a b c B) (ex6PolyH a B c p q) Set.univ := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  refine isPolynomiallyFirstIntegralOn_of_grad_ne_zero isOpen_univ
    (isFullMeasureOpenOn_ex6Poly a B c hB)
    (fun _ hx ↦ grad_ex6PolyH_ne_zero hq hx) fun x _ ↦ ?_
  simp only [grad_ex6PolyH, ex6Field_def, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hb]
  have huq : (x 0 * x 1) ^ (q - 1) * (x 0 * x 1) = (x 0 * x 1) ^ q := by
    conv_rhs => rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hq), pow_succ]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [Nat.cast_zero, zero_add, zero_mul, sub_zero, add_zero, pow_zero, mul_one]
    have hlin : (a * x 0 + -(q : ℝ) * B / q * x 1 + c) +
        (a * (-(q : ℝ) * B / q) / B * x 0 + B * x 1 - c) = 0 := by field_simp [hB, hqR]; ring
    calc _ = (q : ℝ) * (x 0 * x 1) ^ q * ((a * x 0 + -(q : ℝ) * B / q * x 1 + c) +
            (a * (-(q : ℝ) * B / q) / B * x 0 + B * x 1 - c)) := by rw [← huq]; ring
      _ = 0 := by rw [hlin, mul_zero]
  · have hppow : (B * x 1 - a * x 0 - c) ^ (p - 1) * (B * x 1 - a * x 0 - c) =
        (B * x 1 - a * x 0 - c) ^ p := by conv_rhs => rw [← Nat.sub_add_cancel hp, pow_succ]
    have hlin : ((q : ℝ) * (B * x 1 - a * x 0 - c) - (p : ℝ) * a * x 0) *
          (a * x 0 + -((p : ℝ) + q) * B / q * x 1 + c) +
        ((q : ℝ) * (B * x 1 - a * x 0 - c) + (p : ℝ) * B * x 1) *
          (a * (-((p : ℝ) + q) * B / q) / B * x 0 + B * x 1 - c) = 0 := by
      field_simp [hB, hqR]; ring
    calc _ = (x 0 * x 1) ^ q * (B * x 1 - a * x 0 - c) ^ (p - 1) *
            (((q : ℝ) * (B * x 1 - a * x 0 - c) - (p : ℝ) * a * x 0) *
                (a * x 0 + -((p : ℝ) + q) * B / q * x 1 + c) +
              ((q : ℝ) * (B * x 1 - a * x 0 - c) + (p : ℝ) * B * x 1) *
                (a * (-((p : ℝ) + q) * B / q) / B * x 0 + B * x 1 - c)) := by
          rw [← huq, ← hppow]; ring
      _ = 0 := by rw [hlin, mul_zero]

/-- When `b = -(p + q) B / q` with `q ≠ 0` and `B ≠ 0`, `ex6Field a b c B` is globally
polynomially completely integrable on `ℝ²`. -/
theorem ex6Field_polynomiallyCompletelyIntegrableOn_univ
    {a b c B : ℝ} {p q : ℕ} (hB : B ≠ 0) (hq : q ≠ 0)
    (hb : b = -((p : ℝ) + q) * B / q) :
    IsPolynomiallyCompletelyIntegrableOn (ex6Field a b c B) Set.univ := by
  refine ⟨fun _ ↦ ex6PolyH a B c p q,
    fun _ ↦ ex6Field_polynomiallyFirstIntegralOn_univ hB hq hb, ?_⟩
  rw [isFunctionallyIndependentOn_pi_fin_one_iff]
  exact ⟨_, isFullMeasureOpenOn_ex6Poly a B c hB, fun _ hx ↦ grad_ex6PolyH_ne_zero hq hx⟩

end Example6

/-! ### Example 7: Second planar Lotka–Volterra family -/

section Example7

/-- Second Lotka–Volterra vector field in Example 7. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ex7Field (a b c B : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 0 * (a * x 0 + b * x 1 + c),
    x 1 * ((a * (B - b) / b) * x 0 + (B / 2) * x 1 + B * c / b)]
theorem ex7Field_def (a b c B : ℝ) (x : Fin 2 → ℝ) : ex7Field a b c B x =
    ![x 0 * (a * x 0 + b * x 1 + c),
      x 1 * ((a * (B - b) / b) * x 0 + (B / 2) * x 1 + B * c / b)] := rfl
@[simp, grind =] theorem ex7Field_apply (a b c B : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    ex7Field a b c B x i =
      ![x 0 * (a * x 0 + b * x 1 + c),
        x 1 * ((a * (B - b) / b) * x 0 + (B / 2) * x 1 + B * c / b)] i := rfl

/-- Polynomial pullback map `Φ(x, y) = (x, c y + a x y + (b / 2) y^2)` for Example 7. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ex7Phi (a b c : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 0, c * x 1 + a * x 0 * x 1 + (b / 2) * x 1 ^ 2]
theorem ex7Phi_def (a b c : ℝ) (x : Fin 2 → ℝ) :
    ex7Phi a b c x = ![x 0, c * x 1 + a * x 0 * x 1 + (b / 2) * x 1 ^ 2] := rfl
@[simp, grind =] theorem ex7Phi_apply (a b c : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    ex7Phi a b c x i = ![x 0, c * x 1 + a * x 0 * x 1 + (b / 2) * x 1 ^ 2] i := rfl

/-- Linear reduced vector field `G(u, v) = (u, (B / b) v)` for Example 7. -/
@[expose, nolint defsWithUnderscore] noncomputable def ex7G (b B : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![u 0, (B / b) * u 1]
theorem ex7G_def (b B : ℝ) (u : Fin 2 → ℝ) : ex7G b B u = ![u 0, (B / b) * u 1] := rfl
@[simp, grind =] theorem ex7G_apply (b B : ℝ) (u : Fin 2 → ℝ) (i : Fin 2) :
    ex7G b B u i = ![u 0, (B / b) * u 1] i := rfl

/-- Polynomial first integral `I(u, v) = u^q v^p` of `ex7G` when `-b / B = p / q`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ex7PolyI (p q : ℕ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 ^ q * MvPolynomial.X 1 ^ p
theorem ex7PolyI_def (p q : ℕ) : ex7PolyI p q = MvPolynomial.X 0 ^ q * MvPolynomial.X 1 ^ p := rfl
@[simp, grind =] theorem eval_ex7PolyI (p q : ℕ) (u : Fin 2 → ℝ) :
    MvPolynomial.eval u (ex7PolyI p q) = u 0 ^ q * u 1 ^ p := by simp [ex7PolyI_def]

/-- Polynomial first integral `H(x, y) = x^q (c y + a x y + (b / 2) y^2)^p` of `ex7Field`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ex7PolyH (a b c : ℝ) (p q : ℕ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 ^ q *
    (MvPolynomial.C c * MvPolynomial.X 1 + MvPolynomial.C a * MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.C (b / 2) * MvPolynomial.X 1 ^ 2) ^ p
theorem ex7PolyH_def (a b c : ℝ) (p q : ℕ) : ex7PolyH a b c p q = MvPolynomial.X 0 ^ q *
    (MvPolynomial.C c * MvPolynomial.X 1 + MvPolynomial.C a * MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.C (b / 2) * MvPolynomial.X 1 ^ 2) ^ p := rfl
@[simp, grind =] theorem eval_ex7PolyH (a b c : ℝ) (p q : ℕ) (x : Fin 2 → ℝ) :
    MvPolynomial.eval x (ex7PolyH a b c p q) =
      x 0 ^ q * (c * x 1 + a * x 0 * x 1 + (b / 2) * x 1 ^ 2) ^ p := by simp [ex7PolyH_def]

/-- First `C^l` first integral `I₁(u, v) = u |v|^(-b / B)` of `ex7G`. -/
@[expose, nolint defsWithUnderscore] noncomputable def ex7I₁ (b B : ℝ) (u : Fin 2 → ℝ) : ℝ :=
  u 0 * signedOrAbsRpow (-b / B) (u 1)
theorem ex7I₁_def (b B : ℝ) (u : Fin 2 → ℝ) :
    ex7I₁ b B u = u 0 * signedOrAbsRpow (-b / B) (u 1) := rfl
@[simp, grind =] theorem ex7I₁_apply (b B : ℝ) (u : Fin 2 → ℝ) :
    ex7I₁ b B u = u 0 * signedOrAbsRpow (-b / B) (u 1) := rfl

/-- First `C^l` first integral `H₁(x, y) = x |c y + a x y + (b / 2) y^2|^(-b / B)` of
`ex7Field`. -/
@[expose, nolint defsWithUnderscore] noncomputable def ex7H₁ (a b c B : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  x 0 * signedOrAbsRpow (-b / B) (c * x 1 + a * x 0 * x 1 + (b / 2) * x 1 ^ 2)
theorem ex7H₁_def (a b c B : ℝ) (x : Fin 2 → ℝ) : ex7H₁ a b c B x =
    x 0 * signedOrAbsRpow (-b / B) (c * x 1 + a * x 0 * x 1 + (b / 2) * x 1 ^ 2) := rfl
@[simp, grind =] theorem ex7H₁_apply (a b c B : ℝ) (x : Fin 2 → ℝ) : ex7H₁ a b c B x =
    x 0 * signedOrAbsRpow (-b / B) (c * x 1 + a * x 0 * x 1 + (b / 2) * x 1 ^ 2) := rfl

/-- Second `C^l` first integral `I₂(u, v) = v |u|^(-B / b)` of `ex7G`. -/
@[expose, nolint defsWithUnderscore] noncomputable def ex7I₂ (b B : ℝ) (u : Fin 2 → ℝ) : ℝ :=
  u 1 * signedOrAbsRpow (-B / b) (u 0)
theorem ex7I₂_def (b B : ℝ) (u : Fin 2 → ℝ) :
    ex7I₂ b B u = u 1 * signedOrAbsRpow (-B / b) (u 0) := rfl
@[simp, grind =] theorem ex7I₂_apply (b B : ℝ) (u : Fin 2 → ℝ) :
    ex7I₂ b B u = u 1 * signedOrAbsRpow (-B / b) (u 0) := rfl

/-- Second `C^l` first integral `H₂(x, y) = (c y + a x y + (b / 2) y^2) |x|^(-B / b)` of
`ex7Field`. -/
@[expose, nolint defsWithUnderscore] noncomputable def ex7H₂ (a b c B : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  (c * x 1 + a * x 0 * x 1 + (b / 2) * x 1 ^ 2) * signedOrAbsRpow (-B / b) (x 0)
theorem ex7H₂_def (a b c B : ℝ) (x : Fin 2 → ℝ) : ex7H₂ a b c B x =
    (c * x 1 + a * x 0 * x 1 + (b / 2) * x 1 ^ 2) * signedOrAbsRpow (-B / b) (x 0) := rfl
@[simp, grind =] theorem ex7H₂_apply (a b c B : ℝ) (x : Fin 2 → ℝ) : ex7H₂ a b c B x =
    (c * x 1 + a * x 0 * x 1 + (b / 2) * x 1 ^ 2) * signedOrAbsRpow (-B / b) (x 0) := rfl

private lemma partialDeriv_ex7Phi_0 (a b c : ℝ) (j : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv j (fun y ↦ ex7Phi a b c y 0) x = if j = 0 then 1 else 0 := by
  have hfun : (fun y ↦ ex7Phi a b c y 0) = fun y ↦ y 0 := rfl; rw [hfun, partialDeriv_coord2]

private lemma partialDeriv_ex7Phi_1 (a b c : ℝ) (j : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv j (fun y ↦ ex7Phi a b c y 1) x =
      if j = 0 then a * x 1 else c + a * x 0 + b * x 1 := by
  have hfun : (fun y ↦ ex7Phi a b c y 1) =
      fun y ↦ c * y 1 + a * (y 0 * y 1) + (b / 2) * y 1 ^ 2 := by
    ext y; simp only [ex7Phi_apply, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  rw [hfun, partialDeriv_add j (by fun_prop) (by fun_prop),
    partialDeriv_add j (by fun_prop) (by fun_prop),
    partialDeriv_const_mul, partialDeriv_const_mul, partialDeriv_const_mul,
    partialDeriv_mul j (by fun_prop) (by fun_prop), partialDeriv_pow_two2 j (by fun_prop)]
  revert j; rw [Fin.forall_fin_two]
  simp only [partialDeriv_coord2, ↓reduceIte, fin2_one_ne_zero, fin2_one_ne_zero.symm]
  constructor <;> ring

/-- Exact adjugate pullback identity for Example 7 when `b ≠ 0`. -/
theorem adjugate_ex7Phi_mulVec {a b c B : ℝ} (hb : b ≠ 0) (x : Fin 2 → ℝ) :
    (coordJacobianMatrix (ex7Phi a b c) x).adjugate *ᵥ ex7G b B (ex7Phi a b c x) =
      ex7Field a b c B x :=
  adjugate_two_mulVec_of_ite (partialDeriv_ex7Phi_0 a b c) (partialDeriv_ex7Phi_1 a b c)
    (fun y ↦ by
      simp only [ex7G_apply, ex7Phi_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_mul, sub_zero, ex7Field_apply, one_mul]
      constructor <;> (field_simp [hb]; ring)) x

/-- Explicit Jacobian determinant `det(D(ex7Phi a b c)(x)) = c + a * x 0 + b * x 1` for
Example 7. -/
theorem det_coordJacobianMatrix_ex7Phi (a b c : ℝ) (x : Fin 2 → ℝ) :
    (coordJacobianMatrix (ex7Phi a b c) x).det = c + a * x 0 + b * x 1 := by
  rw [det_two_of_ite (partialDeriv_ex7Phi_0 a b c) (partialDeriv_ex7Phi_1 a b c)]; ring

private lemma analyticOnNhd_ex7Phi (a b c : ℝ) : AnalyticOnNhd ℝ (ex7Phi a b c) Set.univ :=
  analyticOnNhd_fin2 (analyticAt_coord2 0) fun x ↦
    ((analyticAt_const.mul (analyticAt_coord2 1 x)).add
      ((analyticAt_const.mul (analyticAt_coord2 0 x)).mul (analyticAt_coord2 1 x))).add
      (analyticAt_const.mul ((analyticAt_coord2 1 x).pow 2))

/-- The map `ex7Phi a b c` preserves dimension on `Set.univ` whenever `b ≠ 0`. -/
theorem preservesDimensionOn_ex7Phi {a b c : ℝ} (hb : b ≠ 0) :
    PreservesDimensionOn (ex7Phi a b c) Set.univ := by
  refine preservesDimensionOn_of_det_fin2 (analyticOnNhd_ex7Phi a b c)
    (fun x _ ↦ (analyticAt_const.add (analyticAt_const.mul (analyticAt_coord2 0 x))).add
      (analyticAt_const.mul (analyticAt_coord2 1 x)))
    ?_ (det_coordJacobianMatrix_ex7Phi a b c)
  by_cases h1 : c + a * 0 + b * 1 = 0
  · exact ⟨![0, 2], fun h2 ↦ hb (by linarith [show c + a * 0 + b * 2 = 0 from h2])⟩
  · exact ⟨![0, 1], h1⟩

private lemma grad_ex7PolyI (p q : ℕ) (u : Fin 2 → ℝ) :
    grad (fun v ↦ MvPolynomial.eval v (ex7PolyI p q)) u =
      ![(q : ℝ) * u 0 ^ (q - 1) * u 1 ^ p, (p : ℝ) * u 0 ^ q * u 1 ^ (p - 1)] := by
  have hfun : (fun v : Fin 2 → ℝ ↦ MvPolynomial.eval v (ex7PolyI p q)) =
      fun v ↦ v 0 ^ q * v 1 ^ p := funext fun v ↦ eval_ex7PolyI p q v
  rw [hfun]; refine grad_eq_of_partialDeriv2 ?_ ?_
  · rw [partialDeriv_mul 0 (by fun_prop) (by fun_prop), partialDeriv_pow2 0 (by fun_prop) q,
      partialDeriv_pow2 0 (by fun_prop) p, partialDeriv_coord2, partialDeriv_coord2]
    simp only [↓reduceIte, fin2_one_ne_zero.symm]; ring
  · rw [partialDeriv_mul 1 (by fun_prop) (by fun_prop), partialDeriv_pow2 1 (by fun_prop) q,
      partialDeriv_pow2 1 (by fun_prop) p, partialDeriv_coord2, partialDeriv_coord2]
    simp only [↓reduceIte, fin2_one_ne_zero]; ring

private lemma isFullMeasureOpenOn_coords_ne_zero_fin2 :
    IsFullMeasureOpenOn {u : Fin 2 → ℝ | u 0 * u 1 ≠ 0} Set.univ :=
  isFullMeasureOpenOn_ne_zero_fin2
    (fun u _ ↦ (analyticAt_coord2 0 u).mul (analyticAt_coord2 1 u)) ⟨![1, 1], by norm_num⟩

private lemma grad_ex7PolyI_ne_zero {p q : ℕ} (hq : 1 ≤ q)
    {u : Fin 2 → ℝ} (hu : u 0 * u 1 ≠ 0) :
    grad (fun v ↦ MvPolynomial.eval v (ex7PolyI p q)) u ≠ 0 := by
  intro h; have h0 := congrFun h 0; rw [grad_ex7PolyI] at h0
  simp only [Matrix.cons_val_zero, Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero,
    pow_eq_zero_iff'] at h0
  rcases h0 with (h0a | ⟨h0b, _⟩) | ⟨h0c, _⟩
  · omega
  · exact (mul_ne_zero_iff.mp hu).1 h0b
  · exact (mul_ne_zero_iff.mp hu).2 h0c

/-- When `-b / B = p / q` with `1 ≤ p, q`, `ex7PolyI p q` is a global polynomial first integral
of `ex7G b B` on `ℝ²`. -/
theorem ex7G_polynomiallyFirstIntegralOn_univ
    {b B : ℝ} {p q : ℕ} (hb : b ≠ 0) (hB : B ≠ 0) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hrat : -b / B = (p : ℝ) / q) :
    IsPolynomiallyFirstIntegralOn (ex7G b B) (ex7PolyI p q) Set.univ := by
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine isPolynomiallyFirstIntegralOn_of_grad_ne_zero isOpen_univ
    isFullMeasureOpenOn_coords_ne_zero_fin2
    (fun _ hu ↦ grad_ex7PolyI_ne_zero hq hu) fun u _ ↦ ?_
  simp only [grad_ex7PolyI, ex7G_def, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hqpow : u 0 ^ (q - 1) * u 0 = u 0 ^ q := by
    conv_rhs => rw [← Nat.sub_add_cancel hq, pow_succ]
  have hppow : u 1 ^ (p - 1) * u 1 = u 1 ^ p := by
    conv_rhs => rw [← Nat.sub_add_cancel hp, pow_succ]
  have hBb : B / b = -(q : ℝ) / p := by
    have hmul : (-b) * (q : ℝ) = (p : ℝ) * B := by
      have := congrArg (fun t ↦ t * (B * q)) hrat; field_simp [hB, hqR] at this; linarith
    field_simp [hb, hpR]; linarith
  calc _ = ((q : ℝ) + (p : ℝ) * (B / b)) * u 0 ^ q * u 1 ^ p := by
        calc _ = (q : ℝ) * (u 0 ^ (q - 1) * u 0) * u 1 ^ p +
              (p : ℝ) * (B / b) * u 0 ^ q * (u 1 ^ (p - 1) * u 1) := by ring
          _ = _ := by rw [hqpow, hppow]; ring
    _ = 0 := by rw [hBb]; field_simp [hpR]; ring

/-- When `-b / B = p / q` with `1 ≤ p, q`, `ex7G b B` is globally polynomially completely
integrable on `ℝ²`. -/
theorem ex7G_polynomiallyCompletelyIntegrableOn_univ
    {b B : ℝ} {p q : ℕ} (hb : b ≠ 0) (hB : B ≠ 0) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hrat : -b / B = (p : ℝ) / q) :
    IsPolynomiallyCompletelyIntegrableOn (ex7G b B) Set.univ := by
  refine ⟨fun _ ↦ ex7PolyI p q,
    fun _ ↦ ex7G_polynomiallyFirstIntegralOn_univ hb hB hp hq hrat, ?_⟩
  rw [isFunctionallyIndependentOn_pi_fin_one_iff]
  exact ⟨_, isFullMeasureOpenOn_coords_ne_zero_fin2, fun _ hu ↦ grad_ex7PolyI_ne_zero hq hu⟩

private lemma isFullMeasureOpenOn_ex7Poly (a b c : ℝ) (hb : b ≠ 0) :
    IsFullMeasureOpenOn {x : Fin 2 → ℝ |
      (c + a * x 0 + b * x 1) * x 0 * (c * x 1 + a * x 0 * x 1 + (b / 2) * x 1 ^ 2) ≠ 0}
      Set.univ := by
  refine isFullMeasureOpenOn_ne_zero_fin2 (fun x _ ↦ ?_) ?_
  · exact (((analyticAt_const.add (analyticAt_const.mul (analyticAt_coord2 0 x))).add
      (analyticAt_const.mul (analyticAt_coord2 1 x))).mul (analyticAt_coord2 0 x)).mul
      (((analyticAt_const.mul (analyticAt_coord2 1 x)).add
        ((analyticAt_const.mul (analyticAt_coord2 0 x)).mul (analyticAt_coord2 1 x))).add
        (analyticAt_const.mul ((analyticAt_coord2 1 x).pow 2)))
  · by_contra hall; push Not at hall
    have h1 := hall ![1, 1]; have h2 := hall ![1, 2]
    have h3 := hall ![1, 3]; have h4 := hall ![1, 4]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_one, mul_eq_zero] at h1 h2 h3 h4
    rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b <;>
      rcases h3 with h3a | h3b <;> rcases h4 with h4a | h4b <;>
      exact hb (by linarith)

private lemma ex7_pullback_integrability_aux (a c : ℝ) {b B : ℝ} (hb : b ≠ 0) {k : ℕ}
    (hk : 1 ≤ k) (I H : (Fin 2 → ℝ) → ℝ)
    (hG : IsFirstIntegralOn k (ex7G b B) I Set.univ ∧
      IsCompletelyIntegrableOn k (ex7G b B) Set.univ)
    (hcomp : I ∘ ex7Phi a b c = H) :
    IsFirstIntegralOn k (ex7Field a b c B) H Set.univ ∧
      IsCompletelyIntegrableOn k (ex7Field a b c B) Set.univ :=
  pullbackFirstIntegralAndCI_univ_fin2 hk I H hG (analyticOnNhd_ex7Phi a b c)
    (preservesDimensionOn_ex7Phi hb) (adjugate_ex7Phi_mulVec (a := a) (c := c) hb) hcomp

/-- When `-b / B = p / q` with `1 ≤ p, q`, `ex7PolyH a b c p q` is a global polynomial first
integral of `ex7Field a b c B` on `ℝ²`. -/
theorem ex7Field_polynomiallyFirstIntegralOn_univ
    {a b c B : ℝ} {p q : ℕ} (hb : b ≠ 0) (hB : B ≠ 0) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hrat : -b / B = (p : ℝ) / q) :
    IsPolynomiallyFirstIntegralOn (ex7Field a b c B) (ex7PolyH a b c p q) Set.univ := by
  have hcomp : (fun x : Fin 2 → ℝ ↦ MvPolynomial.eval x (ex7PolyH a b c p q)) =
      (fun u : Fin 2 → ℝ ↦ MvPolynomial.eval u (ex7PolyI p q)) ∘ ex7Phi a b c := by
    ext x; simp [eval_ex7PolyH, eval_ex7PolyI]
  rw [isPolynomiallyFirstIntegralOn_iff, hcomp]
  exact isFirstIntegralOn_comp_adjugate (R := fun _ ↦ (1 : ℝ)) isOpen_univ isOpen_univ
    (ex7G_polynomiallyFirstIntegralOn_univ hb hB hp hq hrat)
    ((analyticOnNhd_ex7Phi a b c).contDiffOn isOpen_univ.uniqueDiffOn |>.of_le le_top)
    (preservesDimensionOn_ex7Phi hb) (mapsTo_univ _ _)
    fun x _ ↦ by simpa only [one_smul] using (adjugate_ex7Phi_mulVec (a := a) (c := c) hb x).symm

/-- When `-b / B = p / q` with `1 ≤ p, q`, `ex7Field a b c B` is globally polynomially
completely integrable on `ℝ²`. -/
theorem ex7Field_polynomiallyCompletelyIntegrableOn_univ
    {a b c B : ℝ} {p q : ℕ} (hb : b ≠ 0) (hB : B ≠ 0) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hrat : -b / B = (p : ℝ) / q) :
    IsPolynomiallyCompletelyIntegrableOn (ex7Field a b c B) Set.univ := by
  have hcomp : (fun x : Fin 2 → ℝ ↦ MvPolynomial.eval x (ex7PolyH a b c p q)) =
      (fun u : Fin 2 → ℝ ↦ MvPolynomial.eval u (ex7PolyI p q)) ∘ ex7Phi a b c := by
    ext x; simp [eval_ex7PolyH, eval_ex7PolyI]
  refine ⟨fun _ ↦ ex7PolyH a b c p q,
    fun _ ↦ ex7Field_polynomiallyFirstIntegralOn_univ hb hB hp hq hrat, ?_⟩
  rw [isFunctionallyIndependentOn_pi_fin_one_iff]
  refine ⟨_, isFullMeasureOpenOn_ex7Poly a b c hb, fun x hx ↦ ?_⟩
  rw [hcomp]
  have hdet : (coordJacobianMatrix (ex7Phi a b c) x).det ≠ 0 := by
    rw [det_coordJacobianMatrix_ex7Phi]; exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hx).1).1
  have hli := (linearIndependent_grad_comp_iff
    (I := fun _ : Fin 1 ↦ fun u ↦ MvPolynomial.eval u (ex7PolyI p q))
    (fun _ ↦ (contDiff_mvPolynomial_eval _).differentiable (by norm_num) _)
    ((analyticOnNhd_ex7Phi a b c x (mem_univ x)).differentiableAt) hdet).mpr
  refine (linearIndependent_unique_iff (M := Fin 2 → ℝ) (v := fun _ : Fin 1 ↦
      grad ((fun u ↦ MvPolynomial.eval u (ex7PolyI p q)) ∘ ex7Phi a b c) x)).mp (hli ?_)
  rw [linearIndependent_unique_iff]
  refine grad_ex7PolyI_ne_zero hq ?_
  simpa [ex7Phi_apply] using mul_ne_zero
    (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hx).1).2 (mul_ne_zero_iff.mp hx).2

private lemma neg_div_pos_of_mul_neg {b B : ℝ} (hbB : b * B < 0) : 0 < -b / B := by
  rcases lt_trichotomy B 0 with hB | rfl | hB
  · exact div_pos_of_neg_of_neg (neg_lt_zero.mpr (by nlinarith)) hB
  · simp at hbB
  · exact div_pos (neg_pos.mpr (by nlinarith)) hB

private lemma ex7_coord_integrability_aux {b B r : ℝ} (hr : 0 < r)
    (i j : Fin 2) (hij : i ≠ j)
    (horth_eq : (if i = 0 then (1 : ℝ) else B / b) + r * (if j = 0 then (1 : ℝ) else B / b) = 0)
    (hl : 1 ≤ Nat.floor r) :
    IsFirstIntegralOn (Nat.floor r) (ex7G b B) (fun u ↦ u i * signedOrAbsRpow r (u j)) Set.univ ∧
      IsCompletelyIntegrableOn (Nat.floor r) (ex7G b B) Set.univ := by
  have hcont : ContDiff ℝ (Nat.floor r) (fun u : Fin 2 → ℝ ↦ u i * signedOrAbsRpow r (u j)) :=
    (contDiff_coord2 (Nat.floor r) i).mul
      ((contDiff_signedOrAbsRpow_of_le (Nat.floor_le hr.le)).comp (contDiff_coord2 (Nat.floor r) j))
  have hgrad : ∀ {u : Fin 2 → ℝ} (hu : u j ≠ 0),
      grad (fun v ↦ v i * signedOrAbsRpow r (v j)) u =
        ![if i = 0 then signedOrAbsRpow r (u j) else u i * (r * signedOrAbsRpow r (u j) / u j),
          if i = 1 then signedOrAbsRpow r (u j)
            else u i * (r * signedOrAbsRpow r (u j) / u j)] := by
    intro u hu; refine grad_eq_of_partialDeriv2 ?_ ?_
    · rw [partialDeriv_mul_signedOrAbsRpow 0 (by fun_prop) (by fun_prop) hu,
        partialDeriv_coord2, partialDeriv_coord2]
      fin_cases i <;> fin_cases j <;> simp_all
    · rw [partialDeriv_mul_signedOrAbsRpow 1 (by fun_prop) (by fun_prop) hu,
        partialDeriv_coord2, partialDeriv_coord2]
      fin_cases i <;> fin_cases j <;> simp_all
  refine firstIntegralAndCI_univ_fin2 hl hcont (by unfold ex7G; fun_prop)
    (isFullMeasureOpenOn_ne_zero_fin2 (fun u _ ↦ analyticAt_coord2 j u)
      ⟨Pi.single j 1, by simp⟩)
    (fun u hu hzero ↦ ?_) (fun v (hv : v j ≠ 0) ↦ ?_)
  · have hk := congrFun hzero i; rw [hgrad hu] at hk
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · simp only [Matrix.cons_val_zero, Pi.zero_apply, ↓reduceIte] at hk
      exact signedOrAbsRpow_ne_zero hu hk
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply, ↓reduceIte] at hk
      exact signedOrAbsRpow_ne_zero hu hk
  · simp only [hgrad hv, ex7G_def, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · exact (hij rfl).elim
    · simp only [↓reduceIte, zero_ne_one, one_ne_zero] at horth_eq ⊢
      calc _ = signedOrAbsRpow r (v 1) * v 0 * (1 + r * (B / b) * (v 1 / v 1)) := by ring
        _ = 0 := by rw [div_self hv, mul_one, horth_eq, mul_zero]
    · simp only [↓reduceIte, one_ne_zero, mul_one] at horth_eq ⊢
      calc _ = signedOrAbsRpow r (v 0) * v 1 * (B / b + r * (v 0 / v 0)) := by ring
        _ = 0 := by rw [div_self hv, mul_one, horth_eq, mul_zero]
    · exact (hij rfl).elim

/-- `ex7I₁ b B` has regularity `C^(⌊-b / B⌋)` on `ℝ²` whenever `b * B < 0`. -/
theorem contDiff_ex7I₁ {b B : ℝ} (hbB : b * B < 0) :
    ContDiff ℝ (Nat.floor (-b / B)) (ex7I₁ b B) :=
  (contDiff_coord2 (Nat.floor (-b / B)) 0).mul
    ((contDiff_signedOrAbsRpow_of_le (Nat.floor_le (neg_div_pos_of_mul_neg hbB).le)).comp
      (contDiff_coord2 (Nat.floor (-b / B)) 1))

/-- `ex7H₁ a b c B` has regularity `C^(⌊-b / B⌋)` on `ℝ²` whenever `b * B < 0`. -/
theorem contDiff_ex7H₁ (a c : ℝ) {b B : ℝ} (hbB : b * B < 0) :
    ContDiff ℝ (Nat.floor (-b / B)) (ex7H₁ a b c B) :=
  (contDiff_ex7I₁ hbB).comp ((analyticOnNhd_ex7Phi a b c).contDiff.of_le le_top)

private lemma ex7G_left_integrability_aux {b B : ℝ} (hbB : b * B < 0)
    (hl : 1 ≤ Nat.floor (-b / B)) :
    IsFirstIntegralOn (Nat.floor (-b / B)) (ex7G b B) (ex7I₁ b B) Set.univ ∧
      IsCompletelyIntegrableOn (Nat.floor (-b / B)) (ex7G b B) Set.univ :=
  ex7_coord_integrability_aux (neg_div_pos_of_mul_neg hbB) 0 1 (by decide)
    (by simp; field_simp [left_ne_zero_of_mul hbB.ne, right_ne_zero_of_mul hbB.ne]; ring) hl

/-- When `b * B < 0` and `1 ≤ ⌊-b / B⌋`, `ex7I₁ b B` is a `C^(⌊-b / B⌋)` first integral of
`ex7G b B` on `ℝ²`. -/
theorem ex7G_firstIntegralOn_univ_left {b B : ℝ} (hbB : b * B < 0) (hl : 1 ≤ Nat.floor (-b / B)) :
    IsFirstIntegralOn (Nat.floor (-b / B)) (ex7G b B) (ex7I₁ b B) Set.univ :=
  (ex7G_left_integrability_aux hbB hl).1

/-- When `b * B < 0` and `1 ≤ ⌊-b / B⌋`, `ex7G b B` is `C^(⌊-b / B⌋)` completely integrable on
`ℝ²`. -/
theorem ex7G_completelyIntegrableOn_univ_left
    {b B : ℝ} (hbB : b * B < 0) (hl : 1 ≤ Nat.floor (-b / B)) :
    IsCompletelyIntegrableOn (Nat.floor (-b / B)) (ex7G b B) Set.univ :=
  (ex7G_left_integrability_aux hbB hl).2

/-- When `b * B < 0` and `1 ≤ ⌊-b / B⌋`, `ex7H₁ a b c B` is a `C^(⌊-b / B⌋)` first integral of
`ex7Field a b c B` on `ℝ²`. -/
theorem ex7Field_firstIntegralOn_univ_left
    (a c : ℝ) {b B : ℝ} (hbB : b * B < 0) (hl : 1 ≤ Nat.floor (-b / B)) :
    IsFirstIntegralOn (Nat.floor (-b / B)) (ex7Field a b c B) (ex7H₁ a b c B) Set.univ :=
  (ex7_pullback_integrability_aux a c (left_ne_zero_of_mul hbB.ne) hl (ex7I₁ b B) (ex7H₁ a b c B)
    (ex7G_left_integrability_aux hbB hl) (by ext x; simp [ex7I₁, ex7Phi, ex7H₁])).1

/-- When `b * B < 0` and `1 ≤ ⌊-b / B⌋`, `ex7Field a b c B` is `C^(⌊-b / B⌋)` completely
integrable on `ℝ²`. -/
theorem ex7Field_completelyIntegrableOn_univ_left
    (a c : ℝ) {b B : ℝ} (hbB : b * B < 0) (hl : 1 ≤ Nat.floor (-b / B)) :
    IsCompletelyIntegrableOn (Nat.floor (-b / B)) (ex7Field a b c B) Set.univ :=
  (ex7_pullback_integrability_aux a c (left_ne_zero_of_mul hbB.ne) hl (ex7I₁ b B) (ex7H₁ a b c B)
    (ex7G_left_integrability_aux hbB hl) (by ext x; simp [ex7I₁, ex7Phi, ex7H₁])).2

/-- `ex7I₂ b B` has regularity `C^(⌊-B / b⌋)` on `ℝ²` whenever `b * B < 0`. -/
theorem contDiff_ex7I₂ {b B : ℝ} (hbB : b * B < 0) :
    ContDiff ℝ (Nat.floor (-B / b)) (ex7I₂ b B) :=
  (contDiff_coord2 (Nat.floor (-B / b)) 1).mul
    ((contDiff_signedOrAbsRpow_of_le
      (Nat.floor_le (neg_div_pos_of_mul_neg (mul_comm b B ▸ hbB)).le)).comp
      (contDiff_coord2 (Nat.floor (-B / b)) 0))

/-- `ex7H₂ a b c B` has regularity `C^(⌊-B / b⌋)` on `ℝ²` whenever `b * B < 0`. -/
theorem contDiff_ex7H₂ (a c : ℝ) {b B : ℝ} (hbB : b * B < 0) :
    ContDiff ℝ (Nat.floor (-B / b)) (ex7H₂ a b c B) :=
  (contDiff_ex7I₂ hbB).comp ((analyticOnNhd_ex7Phi a b c).contDiff.of_le le_top)

private lemma ex7G_right_integrability_aux {b B : ℝ} (hbB : b * B < 0)
    (hl : 1 ≤ Nat.floor (-B / b)) :
    IsFirstIntegralOn (Nat.floor (-B / b)) (ex7G b B) (ex7I₂ b B) Set.univ ∧
      IsCompletelyIntegrableOn (Nat.floor (-B / b)) (ex7G b B) Set.univ :=
  ex7_coord_integrability_aux (neg_div_pos_of_mul_neg (mul_comm b B ▸ hbB)) 1 0 (by decide)
    (by simp; field_simp [left_ne_zero_of_mul hbB.ne]; ring) hl

/-- When `b * B < 0` and `1 ≤ ⌊-B / b⌋`, `ex7I₂ b B` is a `C^(⌊-B / b⌋)` first integral of
`ex7G b B` on `ℝ²`. -/
theorem ex7G_firstIntegralOn_univ_right {b B : ℝ} (hbB : b * B < 0) (hl : 1 ≤ Nat.floor (-B / b)) :
    IsFirstIntegralOn (Nat.floor (-B / b)) (ex7G b B) (ex7I₂ b B) Set.univ :=
  (ex7G_right_integrability_aux hbB hl).1

/-- When `b * B < 0` and `1 ≤ ⌊-B / b⌋`, `ex7G b B` is `C^(⌊-B / b⌋)` completely integrable on
`ℝ²`. -/
theorem ex7G_completelyIntegrableOn_univ_right
    {b B : ℝ} (hbB : b * B < 0) (hl : 1 ≤ Nat.floor (-B / b)) :
    IsCompletelyIntegrableOn (Nat.floor (-B / b)) (ex7G b B) Set.univ :=
  (ex7G_right_integrability_aux hbB hl).2

/-- When `b * B < 0` and `1 ≤ ⌊-B / b⌋`, `ex7H₂ a b c B` is a `C^(⌊-B / b⌋)` first integral of
`ex7Field a b c B` on `ℝ²`. -/
theorem ex7Field_firstIntegralOn_univ_right
    (a c : ℝ) {b B : ℝ} (hbB : b * B < 0) (hl : 1 ≤ Nat.floor (-B / b)) :
    IsFirstIntegralOn (Nat.floor (-B / b)) (ex7Field a b c B) (ex7H₂ a b c B) Set.univ :=
  (ex7_pullback_integrability_aux a c (left_ne_zero_of_mul hbB.ne) hl (ex7I₂ b B) (ex7H₂ a b c B)
    (ex7G_right_integrability_aux hbB hl) (by ext x; simp [ex7I₂, ex7Phi, ex7H₂])).1

/-- When `b * B < 0` and `1 ≤ ⌊-B / b⌋`, `ex7Field a b c B` is `C^(⌊-B / b⌋)` completely
integrable on `ℝ²`. -/
theorem ex7Field_completelyIntegrableOn_univ_right
    (a c : ℝ) {b B : ℝ} (hbB : b * B < 0) (hl : 1 ≤ Nat.floor (-B / b)) :
    IsCompletelyIntegrableOn (Nat.floor (-B / b)) (ex7Field a b c B) Set.univ :=
  (ex7_pullback_integrability_aux a c (left_ne_zero_of_mul hbB.ne) hl (ex7I₂ b B) (ex7H₂ a b c B)
    (ex7G_right_integrability_aux hbB hl) (by ext x; simp [ex7I₂, ex7Phi, ex7H₂])).2

/-- For every `a, c : ℝ` and `b * B < 0`, setting `l = max ⌊-b / B⌋ ⌊-B / b⌋` gives `1 ≤ l` and
global `C^l` complete integrability on `ℝ²` of both `ex7G b B` and `ex7Field a b c B` with
explicit first integrals `I` and `I ∘ ex7Phi a b c`. -/
theorem ex7Field_exists_completelyIntegrableOn_univ (a c : ℝ) {b B : ℝ} (hbB : b * B < 0) :
    let l := max (Nat.floor (-b / B)) (Nat.floor (-B / b))
    1 ≤ l ∧
      (∃ I : (Fin 2 → ℝ) → ℝ,
        IsFirstIntegralOn l (ex7G b B) I Set.univ ∧
        IsFirstIntegralOn l (ex7Field a b c B) (I ∘ ex7Phi a b c) Set.univ) ∧
      IsCompletelyIntegrableOn l (ex7G b B) Set.univ ∧
      IsCompletelyIntegrableOn l (ex7Field a b c B) Set.univ := by
  have hb : b ≠ 0 := left_ne_zero_of_mul hbB.ne
  have hB : B ≠ 0 := right_ne_zero_of_mul hbB.ne
  have hr1 : 0 < -b / B := neg_div_pos_of_mul_neg hbB
  have hr2 : 0 < -B / b := neg_div_pos_of_mul_neg (mul_comm b B ▸ hbB)
  have hor : (1 : ℝ) ≤ -b / B ∨ (1 : ℝ) ≤ -B / b := by
    by_contra hnot; push Not at hnot
    have hprod : (-b / B) * (-B / b) < 1 := by nlinarith
    have hone : (-b / B) * (-B / b) = 1 := by field_simp [hb, hB]
    linarith
  rcases le_total (Nat.floor (-b / B)) (Nat.floor (-B / b)) with hle | hle
  · have hl : 1 ≤ Nat.floor (-B / b) := hor.elim
      (fun h1 ↦ (Nat.le_floor (by exact_mod_cast h1)).trans hle)
      (fun h2 ↦ Nat.le_floor (by exact_mod_cast h2))
    rw [max_eq_right hle]
    exact ⟨hl, ⟨ex7I₂ b B, ex7G_firstIntegralOn_univ_right hbB hl,
        ex7Field_firstIntegralOn_univ_right a c hbB hl⟩,
      ex7G_completelyIntegrableOn_univ_right hbB hl,
      ex7Field_completelyIntegrableOn_univ_right a c hbB hl⟩
  · have hl : 1 ≤ Nat.floor (-b / B) := hor.elim
      (fun h1 ↦ Nat.le_floor (by exact_mod_cast h1))
      (fun h2 ↦ (Nat.le_floor (by exact_mod_cast h2)).trans hle)
    rw [max_eq_left hle]
    exact ⟨hl, ⟨ex7I₁ b B, ex7G_firstIntegralOn_univ_left hbB hl,
        ex7Field_firstIntegralOn_univ_left a c hbB hl⟩,
      ex7G_completelyIntegrableOn_univ_left hbB hl,
      ex7Field_completelyIntegrableOn_univ_left a c hbB hl⟩

end Example7

/-! ### Example 8: Degenerate-differential planar example -/

section Example8

/-- Degenerate pullback map `Φ(x, y) = (x, s(x))` in Example 8. -/
@[expose, nolint defsWithUnderscore]
def ex8Phi (s : ℝ → ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![x 0, s (x 0)]
theorem ex8Phi_def (s : ℝ → ℝ) (x : Fin 2 → ℝ) : ex8Phi s x = ![x 0, s (x 0)] := rfl
@[simp, grind =] theorem ex8Phi_apply (s : ℝ → ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    ex8Phi s x i = ![x 0, s (x 0)] i := rfl

/-- Reduced vector field `G(u, v) = (1, 2 u)` in Example 8. -/
@[expose, nolint defsWithUnderscore] def ex8G (u : Fin 2 → ℝ) : Fin 2 → ℝ := ![1, 2 * u 0]
theorem ex8G_def (u : Fin 2 → ℝ) : ex8G u = ![1, 2 * u 0] := rfl
@[simp, grind =] theorem ex8G_apply (u : Fin 2 → ℝ) (i : Fin 2) :
    ex8G u i = ![1, 2 * u 0] i := rfl

/-- Planar vector field `(0, 2 x - s'(x))` in Example 8. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ex8Field (s : ℝ → ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![0, 2 * x 0 - deriv s (x 0)]
theorem ex8Field_def (s : ℝ → ℝ) (x : Fin 2 → ℝ) :
    ex8Field s x = ![0, 2 * x 0 - deriv s (x 0)] := rfl
@[simp, grind =] theorem ex8Field_apply (s : ℝ → ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    ex8Field s x i = ![0, 2 * x 0 - deriv s (x 0)] i := rfl

/-- First integral `I(u, v) = u^2 - v` of `ex8G`. -/
@[expose, nolint defsWithUnderscore] def ex8I (u : Fin 2 → ℝ) : ℝ := u 0 ^ 2 - u 1
theorem ex8I_def (u : Fin 2 → ℝ) : ex8I u = u 0 ^ 2 - u 1 := rfl
@[simp, grind =] theorem ex8I_apply (u : Fin 2 → ℝ) : ex8I u = u 0 ^ 2 - u 1 := rfl

/-- Pullback function `H(x, y) = x^2 + s(x)` in Example 8. -/
@[expose, nolint defsWithUnderscore] def ex8H (s : ℝ → ℝ) (x : Fin 2 → ℝ) : ℝ := x 0 ^ 2 + s (x 0)
theorem ex8H_def (s : ℝ → ℝ) (x : Fin 2 → ℝ) : ex8H s x = x 0 ^ 2 + s (x 0) := rfl
@[simp, grind =] theorem ex8H_apply (s : ℝ → ℝ) (x : Fin 2 → ℝ) :
    ex8H s x = x 0 ^ 2 + s (x 0) := rfl

/-- Natural polynomial first integral `J(x, y) = x` in Example 8. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ex8J : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
theorem ex8J_def : ex8J = MvPolynomial.X 0 := rfl
@[simp, grind =] theorem eval_ex8J (x : Fin 2 → ℝ) : MvPolynomial.eval x ex8J = x 0 := by
  simp [ex8J_def]

private lemma partialDeriv_ex8Phi_0 (s : ℝ → ℝ) (j : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv j (fun y ↦ ex8Phi s y 0) x = if j = 0 then 1 else 0 := by
  have hfun : (fun y ↦ ex8Phi s y 0) = fun y ↦ y 0 := rfl; rw [hfun, partialDeriv_coord2]

private lemma partialDeriv_ex8Phi_1 {s : ℝ → ℝ} (hs : Differentiable ℝ s)
    (j : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv j (fun y ↦ ex8Phi s y 1) x = if j = 0 then deriv s (x 0) else 0 := by
  have hfun : (fun y ↦ ex8Phi s y 1) = s ∘ fun y : Fin 2 → ℝ ↦ y 0 := rfl
  rw [hfun, partialDeriv_comp_real j (hs (x 0)) (by fun_prop)]
  revert j; rw [Fin.forall_fin_two]
  simp only [partialDeriv_coord2, ↓reduceIte, fin2_one_ne_zero]; constructor <;> ring

/-- Exact adjugate pullback identity for Example 8 whenever `s` is differentiable. -/
theorem adjugate_ex8Phi_mulVec {s : ℝ → ℝ} (hs : Differentiable ℝ s) (x : Fin 2 → ℝ) :
    (coordJacobianMatrix (ex8Phi s) x).adjugate *ᵥ ex8G (ex8Phi s x) = ex8Field s x :=
  adjugate_two_mulVec_of_ite (partialDeriv_ex8Phi_0 s) (partialDeriv_ex8Phi_1 hs)
    (fun y ↦ by simp; ring) x

/-- The Jacobian determinant of `ex8Phi s` vanishes identically on `ℝ²`. -/
theorem det_coordJacobianMatrix_ex8Phi {s : ℝ → ℝ} (hs : Differentiable ℝ s) (x : Fin 2 → ℝ) :
    (coordJacobianMatrix (ex8Phi s) x).det = 0 := by
  rw [det_two_of_ite (partialDeriv_ex8Phi_0 s) (partialDeriv_ex8Phi_1 hs)]; ring

/-- `ex8Phi s` never preserves dimension on `Set.univ`. -/
theorem not_preservesDimensionOn_ex8Phi (s : ℝ → ℝ) :
    ¬ PreservesDimensionOn (ex8Phi s) Set.univ := by
  intro hpres
  obtain ⟨u, hu⟩ := hpres Set.univ (subset_univ _) isOpen_univ univ_nonempty
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior u hu
  let v : Fin 2 → ℝ := ![u 0, u 1 + r / 2]
  have hv_ball : v ∈ Metric.ball u r := by
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i; revert i; rw [Fin.forall_fin_two]
    refine ⟨by simp [v, hr], ?_⟩
    have hv1 : v 1 = u 1 + r / 2 := rfl
    rw [Real.dist_eq, hv1, add_sub_cancel_left, abs_div, Nat.abs_ofNat, abs_of_pos hr]
    exact half_lt_self hr
  obtain ⟨x, _, hx⟩ := interior_subset hu
  obtain ⟨y, _, hy⟩ := interior_subset (hball hv_ball)
  have hx0 : x 0 = u 0 := congrFun hx 0; have hx1 : s (x 0) = u 1 := congrFun hx 1
  have hy0 : y 0 = u 0 := congrFun hy 0; have hy1 : s (y 0) = u 1 + r / 2 := congrFun hy 1
  rw [hy0, ← hx0, hx1] at hy1; linarith

private lemma grad_ex8I_sub (u : Fin 2 → ℝ) : grad ex8I u = ![2 * u 0, -1] := by
  have hfun : ex8I = fun v ↦ v 0 ^ 2 - v 1 := rfl
  rw [hfun]; refine grad_eq_of_partialDeriv2 ?_ ?_
  · rw [partialDeriv_sub 0 (by fun_prop) (by fun_prop), partialDeriv_pow_two2 0 (by fun_prop),
      partialDeriv_coord2, partialDeriv_coord2]
    simp only [↓reduceIte, fin2_one_ne_zero.symm]; ring
  · rw [partialDeriv_sub 1 (by fun_prop) (by fun_prop), partialDeriv_pow_two2 1 (by fun_prop),
      partialDeriv_coord2, partialDeriv_coord2]
    simp only [↓reduceIte, fin2_one_ne_zero]; ring

/-- `ex8I` (`u^2 - v`) is a `C^ω` first integral of `ex8G` on `ℝ²`. -/
theorem ex8G_firstIntegralOn_univ : IsFirstIntegralOn ⊤ ex8G ex8I Set.univ := by
  have hcont : ContDiffOn ℝ ⊤ ex8I Set.univ :=
    ((contDiff_coord2_pow ⊤ 0 2).sub (contDiff_coord2 ⊤ 1)).contDiffOn
  refine isFirstIntegralOn_pi_iff.mpr
    ⟨le_top, hcont,
      isLocallyNonconstantOn_of_grad_ne_zero_dense subset_closure fun u _ hzero ↦ ?_,
      fun u _ ↦ ?_⟩
  · have h1 := congrFun hzero 1; rw [grad_ex8I_sub u] at h1
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply, neg_eq_zero,
      one_ne_zero] at h1
  · simp only [grad_ex8I_sub u, ex8G_def, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

/-- The function `(u, v) ↦ u^2 + v` is not a first integral of `ex8G` on `ℝ²`, because
`∇(u^2 + v) · G(u, v) = 4u ≠ 0` at `u = 1`. -/
theorem not_ex8G_firstIntegralOn_add :
    ¬ IsFirstIntegralOn 1 ex8G (fun u : Fin 2 → ℝ ↦ u 0 ^ 2 + u 1) Set.univ := by
  intro hfi
  have horth := (isFirstIntegralOn_pi_iff.mp hfi).2.2.2 ![1, 0] (mem_univ _)
  have h0 : partialDeriv 0 (fun u : Fin 2 → ℝ ↦ u 0 ^ 2 + u 1) ![1, 0] = 2 := by
    rw [partialDeriv_add 0 (by fun_prop) (by fun_prop), partialDeriv_pow_two2 0 (by fun_prop),
      partialDeriv_coord2, partialDeriv_coord2]
    simp only [↓reduceIte, fin2_one_ne_zero.symm, Matrix.cons_val_zero]; ring
  have h1 : partialDeriv 1 (fun u : Fin 2 → ℝ ↦ u 0 ^ 2 + u 1) ![1, 0] = 1 := by
    rw [partialDeriv_add 1 (by fun_prop) (by fun_prop), partialDeriv_pow_two2 1 (by fun_prop),
      partialDeriv_coord2, partialDeriv_coord2]
    simp only [↓reduceIte, fin2_one_ne_zero]; ring
  simp only [grad_eq_of_partialDeriv2 h0 h1, ex8G_def, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at horth
  norm_num at horth

/-- When `s` is `C^2` and `t ↦ t^2 + s t` is locally non-constant on `ℝ`, `ex8H s` is a `C^2`
first integral of `ex8Field s` on `ℝ²`. -/
theorem ex8H_isFirstIntegralOn {s : ℝ → ℝ} (hs : ContDiff ℝ 2 s)
    (hnc : IsLocallyNonconstantOn (fun t : ℝ ↦ t ^ 2 + s t) Set.univ) :
    IsFirstIntegralOn 2 (ex8Field s) (ex8H s) Set.univ := by
  have hs_diff : Differentiable ℝ s := hs.differentiable (by norm_num)
  have hcont : ContDiffOn ℝ 2 (ex8H s) Set.univ :=
    ((contDiff_coord2_pow 2 0 2).add (hs.comp (contDiff_coord2 2 0))).contDiffOn
  refine isFirstIntegralOn_pi_iff.mpr ⟨by norm_num, hcont, ?_, ?_⟩
  · intro U _ hUo ⟨x₀, hx₀⟩
    let U₀ : Set ℝ := {t : ℝ | ![t, x₀ 1] ∈ U}
    have hU₀o : IsOpen U₀ := hUo.preimage (continuous_pi fun i ↦ by
      fin_cases i <;> [exact continuous_id; exact continuous_const])
    have hx₀0 : x₀ 0 ∈ U₀ := by
      have heq : ![x₀ 0, x₀ 1] = x₀ := by ext i; fin_cases i <;> rfl
      simpa [U₀, heq] using hx₀
    obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := hnc U₀ (subset_univ _) hU₀o ⟨x₀ 0, hx₀0⟩
    exact ⟨![t₁, x₀ 1], ht₁, ![t₂, x₀ 1], ht₂, by simpa [ex8H_apply] using hne⟩
  · intro x _
    have hfun : ex8H s = fun y : Fin 2 → ℝ ↦ y 0 ^ 2 + (s ∘ fun z : Fin 2 → ℝ ↦ z 0) y := rfl
    have h0 : partialDeriv 0 (ex8H s) x = 2 * x 0 + deriv s (x 0) := by
      rw [hfun, partialDeriv_add 0 (by fun_prop) (hs_diff.comp (by fun_prop)).differentiableAt,
        partialDeriv_pow_two2 0 (by fun_prop),
        partialDeriv_comp_real 0 (hs_diff (x 0)) (by fun_prop), partialDeriv_coord2]
      simp only [↓reduceIte]; ring
    have h1 : partialDeriv 1 (ex8H s) x = 0 := by
      rw [hfun, partialDeriv_add 1 (by fun_prop) (hs_diff.comp (by fun_prop)).differentiableAt,
        partialDeriv_pow_two2 1 (by fun_prop),
        partialDeriv_comp_real 1 (hs_diff (x 0)) (by fun_prop), partialDeriv_coord2]
      simp only [fin2_one_ne_zero, ↓reduceIte]; ring
    simp only [grad_eq_of_partialDeriv2 h0 h1, ex8Field_def, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

private lemma grad_ex8J (x : Fin 2 → ℝ) :
    grad (fun y ↦ MvPolynomial.eval y ex8J) x = ![1, 0] := by
  have hfun : (fun y : Fin 2 → ℝ ↦ MvPolynomial.eval y ex8J) = fun y ↦ y 0 :=
    funext fun y ↦ eval_ex8J y
  rw [hfun]; refine grad_eq_of_partialDeriv2 ?_ ?_
  · rw [partialDeriv_coord2, ite_eq_left rfl]
  · rw [partialDeriv_coord2, ite_eq_right fin2_one_ne_zero]

/-- `ex8J` (`J(x, y) = x`) is a global polynomial first integral of `ex8Field s` on `ℝ²`. -/
theorem ex8J_polynomiallyFirstIntegralOn (s : ℝ → ℝ) :
    IsPolynomiallyFirstIntegralOn (ex8Field s) ex8J Set.univ := by
  refine isPolynomiallyFirstIntegralOn_of_grad_ne_zero isOpen_univ
    (isFullMeasureOpenOn_self isOpen_univ)
    (fun x _ hzero ↦ by
      have h0 := congrFun hzero 0; rw [grad_ex8J] at h0
      simp only [Matrix.cons_val_zero, Pi.zero_apply, one_ne_zero] at h0)
    fun x _ ↦ ?_
  simp only [grad_ex8J, ex8Field_def, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

/-- For every `1 ≤ k : ℕ∞ω` (in particular `k = 2` and `k = ⊤`), `x ↦ MvPolynomial.eval x ex8J`
is a `C^k` first integral of `ex8Field s` on `ℝ²`. -/
theorem ex8J_isFirstIntegralOn (s : ℝ → ℝ) {k : ℕ∞ω} (hk : 1 ≤ k) :
    IsFirstIntegralOn k (ex8Field s) (fun x ↦ MvPolynomial.eval x ex8J) Set.univ :=
  (ex8J_polynomiallyFirstIntegralOn s).isFirstIntegralOn hk

/-- `ex8Field s` is globally polynomially completely integrable on `ℝ²`. -/
theorem ex8Field_polynomiallyCompletelyIntegrableOn (s : ℝ → ℝ) :
    IsPolynomiallyCompletelyIntegrableOn (ex8Field s) Set.univ := by
  refine ⟨fun _ ↦ ex8J, fun _ ↦ ex8J_polynomiallyFirstIntegralOn s, ?_⟩
  rw [isFunctionallyIndependentOn_pi_fin_one_iff]
  exact ⟨Set.univ, isFullMeasureOpenOn_self isOpen_univ, fun x _ hzero ↦ by
    have h0 := congrFun hzero 0; rw [grad_ex8J] at h0
    simp only [Matrix.cons_val_zero, Pi.zero_apply, one_ne_zero] at h0⟩

/-- For every `1 ≤ k : ℕ∞ω` (in particular `k = 2` and `k = ⊤`), `ex8Field s` is globally `C^k`
completely integrable on `ℝ²`. -/
theorem ex8Field_completelyIntegrableOn (s : ℝ → ℝ) {k : ℕ∞ω} (hk : 1 ≤ k) :
    IsCompletelyIntegrableOn k (ex8Field s) Set.univ :=
  (ex8Field_polynomiallyCompletelyIntegrableOn s).isCompletelyIntegrableOn hk

end Example8

end Papers.arxiv_2501_17946
