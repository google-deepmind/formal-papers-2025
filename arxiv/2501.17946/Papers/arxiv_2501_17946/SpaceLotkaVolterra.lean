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
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Papers.arxiv_2501_17946.PowerHelpers
public import Mathlib.NumberTheory.Real.Irrational

import PaperLib.Analysis.Analytic.ZeroSet
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Three-Dimensional Integrable Lotka–Volterra System (Example 13)

Formalization of Example 13 (lines 1039–1153 of `main.tex`, `arXiv:2501.17946v1`) for the 3D
`(a, b, c)` Lotka–Volterra system `x' = x (z - c y)`, `y' = y (x - a z)`,
`z' = z (y - x / (a c))` with `a, c > 0`:

- **Vector field & adjugate pullbacks**: `lv3DField`, Case 1 (`1 ≤ c`: `lv3DR1`, `lv3DPhi1`,
  `lv3DG1`, `lv3DR1_smul_adjugate_lv3DPhi1_mulVec`,
  `lv3DR1_smul_adjugate_lv3DPhi1_mulVec_of_c_eq_one`, `det_coordJacobianMatrix_lv3DPhi1`,
  `det_coordJacobianMatrix_lv3DPhi1_of_c_eq_one`, `preservesDimensionOn_lv3DPhi1`,
  `tendsto_lv3DR1_atTop_of_one_lt`), and Case 2 (`0 < c < 1`: `lv3DR2`, `lv3DPhi2`, `lv3DG2`,
  `lv3DR2_smul_adjugate_lv3DPhi2_mulVec`, `det_coordJacobianMatrix_lv3DPhi2`,
  `preservesDimensionOn_lv3DPhi2`, `tendsto_lv3DR2_atTop_of_lt_one`).
- **Reduced first integrals**: `lv3DI1 = MvPolynomial.X 0` and `lv3DI2GeGe`, `lv3DI2GeLt`,
  `lv3DI2LtGe`, `lv3DI2LtLt`.
- **Global polynomial & `C^k` complete integrability on `Set.univ`**: `lv3DH1`, `lv3DH2Poly`
  (`lv3DField_isPolynomiallyCompletelyIntegrableOn_of_rat`), `lv3DH2GtGt`, `lv3DH2GtLt`,
  `lv3DH2LtGt`, `lv3DH2LtLt`, and complete integrability theorems for `1 ≤ k ≤ min ...`.
- **Source discrepancy notes**: `lv3DH2_gt_gt_not_contDiff_two_erratum` witnesses that lines 1141
  and 1151 of `arXiv:2501.17946v1` require `k ≤ min ...` rather than `k ≥ min ...` (`a = 3 / 2`,
  `c = √2 ∉ ℚ⁺`), and `tendsto_lv3DR1_atTop_of_one_lt` / `tendsto_lv3DR2_atTop_of_lt_one` witness
  why the `c ≠ 1` pullback identities restrict to `{0 < x 2}` and `{0 < x 0}`.

## Source correspondence

From `main.tex` (Section 4, Example 13, lines 1039–1153, `arXiv:2501.17946v1`).

## Formalization Notes

- Lines 1057 and 1070 describe `R(x) = (1 / c) z^{1 - c}` (`c ≥ 1`) and `R(x) = x^{1 - 1 / c}`
  (`c < 1`) as `C^1` functions, whereas for `c > 1` (`1 - c < 0`) `lv3DR1 c` diverges as `z → 0⁺`
  (`tendsto_lv3DR1_atTop_of_one_lt`) and for `0 < c < 1` (`1 - 1 / c < 0`) `lv3DR2 c` diverges as
  `x → 0⁺` (`tendsto_lv3DR2_atTop_of_lt_one`), and real powers require `z > 0` resp. `x > 0`.
  Accordingly, the `c ≠ 1` pullback identities are proved on `{x | 0 < x 2}` and `{x | 0 < x 0}`,
  while global `C^k` complete integrability on `Set.univ` is proved directly.
- Lines 1141 and 1151 print `k ≥ min{...}` instead of `k ≤ min{...}`; at `a = 3 / 2` and
  `c = √2 ∉ ℚ⁺`, `min{⌊3 / 2⌋, ⌊3 / 2 * √2⌋} = 1`, yet `lv3DH2GtGt (3 / 2) (Real.sqrt 2)` fails
  `ContDiff ℝ 2` (`lv3DH2_gt_gt_not_contDiff_two_erratum`).
-/

public section

namespace Papers.arxiv_2501_17946

open PaperLib.Dynamics Filter MeasureTheory Set
open scoped ContDiff Matrix Topology

/-! ### Private coordinate calculus, measure, and regularity helpers -/

section Helpers

private lemma analyticAt_coord3 (i : Fin 3) (x : Fin 3 → ℝ) :
    AnalyticAt ℝ (fun y : Fin 3 → ℝ ↦ y i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).analyticAt x

private lemma contDiff_coord3_nat (n : ℕ) (i : Fin 3) :
    ContDiff ℝ n (fun y : Fin 3 → ℝ ↦ y i) :=
  (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).of_le le_top

private lemma partialDeriv_coord3 (i j : Fin 3) (x : Fin 3 → ℝ) :
    partialDeriv i (fun y ↦ y j) x = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp only [partialDeriv_coord_self, ↓reduceIte]
  · simp only [partialDeriv_coord_of_ne h, h, ↓reduceIte]

private lemma fin3_forall {P : Fin 3 → Prop} : (∀ j, P j) ↔ P 0 ∧ P 1 ∧ P 2 := by
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, ?_⟩
  rintro ⟨h0, h1, h2⟩ j
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
  rcases hj with rfl | rfl | rfl <;> assumption

private lemma fin3_ne_01 : (0 : Fin 3) ≠ 1 := by decide
private lemma fin3_ne_10 : (1 : Fin 3) ≠ 0 := by decide
private lemma fin3_ne_20 : (2 : Fin 3) ≠ 0 := by decide
private lemma fin3_ne_21 : (2 : Fin 3) ≠ 1 := by decide

private lemma grad_eq_of_partialDeriv3 {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} {a b c : ℝ}
    (h0 : partialDeriv 0 f x = a) (h1 : partialDeriv 1 f x = b)
    (h2 : partialDeriv 2 f x = c) : grad f x = ![a, b, c] := by
  ext k; rw [grad_apply]; revert k; rw [fin3_forall]; exact ⟨h0, h1, h2⟩

private lemma isFullMeasureOpenOn_ne_zero3 {f : (Fin 3 → ℝ) → ℝ}
    (hf : AnalyticOnNhd ℝ f Set.univ) (hne : ∃ x, f x ≠ 0) :
    IsFullMeasureOpenOn {x : Fin 3 → ℝ | f x ≠ 0} Set.univ := by
  refine ⟨isOpen_ne.preimage (continuous_iff_continuousAt.mpr
    fun x ↦ (hf x (mem_univ x)).continuousAt), subset_univ _, ?_⟩
  have hdiff : Set.univ \ {x : Fin 3 → ℝ | f x ≠ 0} = {x ∈ Set.univ | f x = 0} := by ext x; simp
  rw [hdiff]; obtain ⟨x₀, hx₀⟩ := hne
  exact hf.volume_setOf_eq_zero_pi isPreconnected_univ ⟨x₀, mem_univ x₀, hx₀⟩

private lemma isFullMeasureOpenOn_inter3 {W₁ W₂ : Set (Fin 3 → ℝ)}
    (h₁ : IsFullMeasureOpenOn W₁ Set.univ) (h₂ : IsFullMeasureOpenOn W₂ Set.univ) :
    IsFullMeasureOpenOn (W₁ ∩ W₂) Set.univ := by
  refine ⟨h₁.isOpen.inter h₂.isOpen, subset_univ _, ?_⟩
  have hcov : Set.univ \ (W₁ ∩ W₂) ⊆ (Set.univ \ W₁) ∪ (Set.univ \ W₂) := by
    rintro x ⟨hx, hnx⟩
    by_cases hx₁ : x ∈ W₁
    · exact Or.inr ⟨hx, fun hx₂ ↦ hnx ⟨hx₁, hx₂⟩⟩
    · exact Or.inl ⟨hx, hx₁⟩
  exact measure_mono_null hcov (measure_union_null h₁.measure_diff_eq_zero h₂.measure_diff_eq_zero)

private lemma isFullMeasureOpenOn_coord_ne_zero3 (i : Fin 3) :
    IsFullMeasureOpenOn {x : Fin 3 → ℝ | x i ≠ 0} Set.univ :=
  isFullMeasureOpenOn_ne_zero3 (fun x _ ↦ analyticAt_coord3 i x) ⟨fun _ ↦ 1, one_ne_zero⟩

private lemma isFullMeasureOpenOn_sub_mul_ne_zero3 (i j : Fin 3) (hij : i ≠ j) (m : ℝ) :
    IsFullMeasureOpenOn {x : Fin 3 → ℝ | x i - m * x j ≠ 0} Set.univ := by
  refine isFullMeasureOpenOn_ne_zero3
    (fun x _ ↦ (analyticAt_coord3 i x).sub (analyticAt_const.mul (analyticAt_coord3 j x))) ?_
  exact ⟨Pi.single i 1, by simp [Pi.single_eq_same, Pi.single_eq_of_ne hij.symm]⟩

private lemma dense_of_isFullMeasureOpenOn_univ {W : Set (Fin 3 → ℝ)}
    (hW : IsFullMeasureOpenOn W Set.univ) : Dense W := by
  rw [dense_iff_closure_eq]
  refine subset_antisymm (subset_univ _) fun v _ ↦ mem_closure_iff.mpr fun U hUo hvU ↦ ?_
  by_contra hemp
  have hsub : U ⊆ Set.univ \ W := fun w hw ↦ ⟨mem_univ w, fun hwW ↦ hemp ⟨w, hw, hwW⟩⟩
  exact (hUo.measure_pos volume ⟨v, hvU⟩).ne' (measure_mono_null hsub hW.measure_diff_eq_zero)

private lemma dotProduct_grad_eq_zero_of_dense {F : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {I : (Fin 3 → ℝ) → ℝ} {W : Set (Fin 3 → ℝ)} (hW : IsFullMeasureOpenOn W Set.univ)
    (hF : Continuous F) (hI : ContDiff ℝ 1 I)
    (horth : ∀ u ∈ W, dotProduct (grad I u) (F u) = 0) (u : Fin 3 → ℝ) :
    dotProduct (grad I u) (F u) = 0 := by
  have hgrad_cont : Continuous (grad I) := by
    rw [continuous_pi_iff]; intro i
    have hev : (fun v ↦ grad I v i) = fun v ↦ fderiv ℝ I v (Pi.single i 1) :=
      funext fun v ↦ by simp [grad_apply, partialDeriv_apply]
    rw [hev]
    exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ)) :
      ((Fin 3 → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ).continuous).comp (hI.continuous_fderiv one_ne_zero)
  have hcont : Continuous (fun v : Fin 3 → ℝ ↦ dotProduct (grad I v) (F v)) := by
    simp only [dotProduct, Fin.sum_univ_three]; fun_prop
  exact (isClosed_eq hcont continuous_const).closure_subset_iff.mpr horth
    (dense_of_isFullMeasureOpenOn_univ hW u)

private lemma signedOrAbsRpow_one (x : ℝ) : signedOrAbsRpow 1 x = x := by
  simpa using signedOrAbsRpow_of_nat 1 x

private lemma contDiff_signedOrAbsRpow_one_nat (n : ℕ) : ContDiff ℝ n (signedOrAbsRpow 1) := by
  have hfun : signedOrAbsRpow 1 = id := funext signedOrAbsRpow_one
  rw [hfun]; exact contDiff_id

private lemma contDiff_two_var_rpow {n : ℕ} {p q : ℝ}
    (hp : ContDiff ℝ n (signedOrAbsRpow p)) (hq : ContDiff ℝ n (signedOrAbsRpow q)) :
    ContDiff ℝ n (fun u : Fin 3 → ℝ ↦ signedOrAbsRpow p (u 1) * signedOrAbsRpow q (u 2)) :=
  (hp.comp (contDiff_coord3_nat n 1)).mul (hq.comp (contDiff_coord3_nat n 2))

private lemma contDiff_three_var_rpow {n : ℕ} {α β γ : ℝ}
    (hα : ContDiff ℝ n (signedOrAbsRpow α)) (hβ : ContDiff ℝ n (signedOrAbsRpow β))
    (hγ : ContDiff ℝ n (signedOrAbsRpow γ)) :
    ContDiff ℝ n (fun x : Fin 3 → ℝ ↦
      signedOrAbsRpow α (x 0) * signedOrAbsRpow β (x 1) * signedOrAbsRpow γ (x 2)) :=
  ((hα.comp (contDiff_coord3_nat n 0)).mul (hβ.comp (contDiff_coord3_nat n 1))).mul
    (hγ.comp (contDiff_coord3_nat n 2))

private lemma linearIndependent_two_of_minor01 {v₀ v₁ : Fin 3 → ℝ}
    (hdet : v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0 ≠ 0) : LinearIndependent ℝ ![v₀, v₁] := by
  rw [Fintype.linearIndependent_iff]; intro g hg j
  have h0 := congrFun hg 0; have h1 := congrFun hg 1
  simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
  have hg1 : g 1 * (v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0) = 0 := by linear_combination v₀ 0 * h1 - v₀ 1 * h0
  have hg0 : g 0 * (v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0) = 0 := by linear_combination v₁ 1 * h0 - v₁ 0 * h1
  have hj : j = 0 ∨ j = 1 := by revert j; decide
  rcases hj with rfl | rfl
  · exact (mul_eq_zero.mp hg0).resolve_right hdet
  · exact (mul_eq_zero.mp hg1).resolve_right hdet

private lemma reduced_two_var_isFirstIntegralOn
    {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : r ≠ 0) (hpq : p = q / r)
    {k : ℕ} (hk : 1 ≤ k)
    (hI_cont : ContDiff ℝ k (fun u : Fin 3 → ℝ ↦ signedOrAbsRpow p (u 1) * signedOrAbsRpow q (u 2)))
    {G : (Fin 3 → ℝ) → Fin 3 → ℝ} (hG : ∀ u, G u = ![0, u 1, -u 2 / r]) :
    IsFirstIntegralOn k G
      (fun u : Fin 3 → ℝ ↦ signedOrAbsRpow p (u 1) * signedOrAbsRpow q (u 2)) Set.univ := by
  let I : (Fin 3 → ℝ) → ℝ := fun u ↦ signedOrAbsRpow p (u 1) * signedOrAbsRpow q (u 2)
  have hI_c1 : ContDiff ℝ 1 I := hI_cont.of_le (Nat.one_le_cast.mpr hk)
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hd1 : ∀ u : Fin 3 → ℝ, DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ signedOrAbsRpow p (y 1)) u :=
    fun u ↦ ((contDiff_signedOrAbsRpow_of_le (by exact_mod_cast hp)).differentiable
      one_ne_zero).differentiableAt.comp u (by fun_prop)
  have hd2 : ∀ u : Fin 3 → ℝ, DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ signedOrAbsRpow q (y 2)) u :=
    fun u ↦ ((contDiff_signedOrAbsRpow_of_le (by exact_mod_cast hq)).differentiable
      one_ne_zero).differentiableAt.comp u (by fun_prop)
  have hgrad_off : ∀ u : Fin 3 → ℝ, u 1 ≠ 0 → u 2 ≠ 0 →
      grad I u =
        ![0, (p * signedOrAbsRpow p (u 1) / u 1) * signedOrAbsRpow q (u 2),
          signedOrAbsRpow p (u 1) * (q * signedOrAbsRpow q (u 2) / u 2)] := by
    intro u hu1 hu2
    refine grad_eq_of_partialDeriv3 ?_ ?_ ?_ <;>
      (change partialDeriv _ (fun y : Fin 3 → ℝ ↦
          signedOrAbsRpow p (y 1) * signedOrAbsRpow q (y 2)) u = _;
       rw [partialDeriv_mul _ (hd1 u) (hd2 u),
        partialDeriv_signedOrAbsRpow_comp _ (by fun_prop) hu1,
        partialDeriv_signedOrAbsRpow_comp _ (by fun_prop) hu2,
        partialDeriv_coord3, partialDeriv_coord3]; simp)
  let W : Set (Fin 3 → ℝ) := {u : Fin 3 → ℝ | u 1 ≠ 0} ∩ {u : Fin 3 → ℝ | u 2 ≠ 0}
  have hW : IsFullMeasureOpenOn W Set.univ :=
    isFullMeasureOpenOn_inter3 (isFullMeasureOpenOn_coord_ne_zero3 1)
      (isFullMeasureOpenOn_coord_ne_zero3 2)
  have hgrad_ne : ∀ u ∈ W, grad I u ≠ 0 := by
    rintro u ⟨(hu1 : u 1 ≠ 0), (hu2 : u 2 ≠ 0)⟩ h0
    have h1 := congrFun h0 1; rw [hgrad_off u hu1 hu2] at h1
    simp only [Matrix.cons_val_one, Pi.zero_apply] at h1
    rcases mul_eq_zero.mp h1 with h1a | hsq
    · rcases div_eq_zero_iff.mp h1a with h1b | hu1z
      · rcases mul_eq_zero.mp h1b with hpz | hsp
        · exact hp0.ne' hpz
        · exact signedOrAbsRpow_ne_zero hu1 hsp
      · exact hu1 hu1z
    · exact signedOrAbsRpow_ne_zero hu2 hsq
  have hind : IsFunctionallyIndependentOn (fun _ : Fin 1 ↦ I) Set.univ :=
    isFunctionallyIndependentOn_pi_fin_one_iff.mpr ⟨W, hW, hgrad_ne⟩
  have hG_cont : Continuous G := by
    have hGfun : G = fun u : Fin 3 → ℝ ↦ ![0, u 1, -u 2 / r] := funext hG
    rw [hGfun, continuous_pi_iff]; intro i; fin_cases i <;> fun_prop
  refine isFirstIntegralOn_pi_iff.mpr
    ⟨Nat.one_le_cast.mpr hk, hI_cont.contDiffOn, hind.isLocallyNonconstantOn isOpen_univ 0,
      fun u _ ↦ dotProduct_grad_eq_zero_of_dense hW hG_cont hI_c1 ?_ u⟩
  rintro v ⟨(hv1 : v 1 ≠ 0), (hv2 : v 2 ≠ 0)⟩
  rw [hgrad_off v hv1 hv2, hG v]
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, zero_add]
  rw [hpq]; field_simp; ring

end Helpers

/-! ### Three-dimensional Lotka–Volterra vector field (Eq. (12)) -/

section VectorField

/-- Three-dimensional Lotka–Volterra vector field
`(x (z - c y), y (x - a z), z (y - x / (a c)))` from Eq. (12). -/
@[expose, nolint defsWithUnderscore]
noncomputable def lv3DField (a c : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 * (x 2 - c * x 1), x 1 * (x 0 - a * x 2), x 2 * (x 1 - x 0 / (a * c))]

/-- Definitional equality for `lv3DField`. -/
theorem lv3DField_def (a c : ℝ) (x : Fin 3 → ℝ) :
    lv3DField a c x =
      ![x 0 * (x 2 - c * x 1), x 1 * (x 0 - a * x 2), x 2 * (x 1 - x 0 / (a * c))] := rfl

/-- Evaluation of `lv3DField`. -/
@[simp, grind =]
theorem lv3DField_apply (a c : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    lv3DField a c x i =
      ![x 0 * (x 2 - c * x 1), x 1 * (x 0 - a * x 2), x 2 * (x 1 - x 0 / (a * c))] i := rfl

private lemma continuous_lv3DField (a c : ℝ) : Continuous (lv3DField a c) := by
  rw [continuous_pi_iff]; intro i; fin_cases i <;> dsimp [lv3DField] <;> fun_prop

end VectorField

/-! ### Case 1 (`1 ≤ c`): integrating factor `lv3DR1`, map `lv3DPhi1`, and reduced field `lv3DG1` -/

section Case1

/-- Inverse integrating factor `R(x, y, z) = (1 / c) z^{1 - c}` for `1 ≤ c`. -/
@[expose, nolint defsWithUnderscore] noncomputable def lv3DR1 (c : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (1 / c) * signedOrAbsRpow (1 - c) (x 2)

/-- Definitional equality for `lv3DR1`. -/
theorem lv3DR1_def (c : ℝ) (x : Fin 3 → ℝ) :
    lv3DR1 c x = (1 / c) * signedOrAbsRpow (1 - c) (x 2) := rfl

/-- Evaluation of `lv3DR1`. -/
@[simp, grind =]
theorem lv3DR1_apply (c : ℝ) (x : Fin 3 → ℝ) :
    lv3DR1 c x = (1 / c) * signedOrAbsRpow (1 - c) (x 2) := rfl

/-- Coordinate map `Φ(x, y, z) = (a c z + c y + x, y, x z^c)` for `1 ≤ c`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lv3DPhi1 (a c : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a * c * x 2 + c * x 1 + x 0, x 1, x 0 * signedOrAbsRpow c (x 2)]

/-- Definitional equality for `lv3DPhi1`. -/
theorem lv3DPhi1_def (a c : ℝ) (x : Fin 3 → ℝ) :
    lv3DPhi1 a c x = ![a * c * x 2 + c * x 1 + x 0, x 1, x 0 * signedOrAbsRpow c (x 2)] := rfl

/-- Evaluation of `lv3DPhi1`. -/
@[simp, grind =]
theorem lv3DPhi1_apply (a c : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    lv3DPhi1 a c x i = ![a * c * x 2 + c * x 1 + x 0, x 1, x 0 * signedOrAbsRpow c (x 2)] i := rfl

/-- Reduced vector field `G(u, v, w) = (0, v, -w / a)` for `1 ≤ c`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lv3DG1 (a : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ := ![0, u 1, -u 2 / a]

/-- Definitional equality for `lv3DG1`. -/
theorem lv3DG1_def (a : ℝ) (u : Fin 3 → ℝ) : lv3DG1 a u = ![0, u 1, -u 2 / a] := rfl

/-- Evaluation of `lv3DG1`. -/
@[simp, grind =]
theorem lv3DG1_apply (a : ℝ) (u : Fin 3 → ℝ) (i : Fin 3) :
    lv3DG1 a u i = ![0, u 1, -u 2 / a] i := rfl

private lemma partialDeriv_lv3DPhi1_0 (a c : ℝ) (j : Fin 3) (x : Fin 3 → ℝ) :
    partialDeriv j (fun y ↦ lv3DPhi1 a c y 0) x =
      if j = 0 then 1 else if j = 1 then c else a * c := by
  have hfun : (fun y ↦ lv3DPhi1 a c y 0) = fun y ↦ a * c * y 2 + c * y 1 + y 0 := rfl
  rw [hfun, partialDeriv_add j (by fun_prop) (by fun_prop),
    partialDeriv_add j (by fun_prop) (by fun_prop), partialDeriv_const_mul,
    partialDeriv_const_mul, partialDeriv_coord3, partialDeriv_coord3, partialDeriv_coord3]
  revert j; rw [fin3_forall]; refine ⟨?_, ?_, ?_⟩ <;> simp

private lemma partialDeriv_lv3DPhi1_1 (a c : ℝ) (j : Fin 3) (x : Fin 3 → ℝ) :
    partialDeriv j (fun y ↦ lv3DPhi1 a c y 1) x = if j = 1 then 1 else 0 :=
  partialDeriv_coord3 j 1 x

private lemma partialDeriv_lv3DPhi1_2_of_ne (a c : ℝ) (j : Fin 3) {x : Fin 3 → ℝ} (hx2 : x 2 ≠ 0) :
    partialDeriv j (fun y ↦ lv3DPhi1 a c y 2) x =
      if j = 0 then signedOrAbsRpow c (x 2)
      else if j = 1 then 0
      else x 0 * (c * signedOrAbsRpow c (x 2) / x 2) := by
  have hfun : (fun y ↦ lv3DPhi1 a c y 2) = fun y ↦ y 0 * signedOrAbsRpow c (y 2) := rfl
  have hx2d : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y 2) x := by fun_prop
  have hd : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ signedOrAbsRpow c (y 2)) x :=
    DifferentiableAt.comp (g := signedOrAbsRpow c) x
      (hasDerivAt_signedOrAbsRpow_of_ne hx2).differentiableAt hx2d
  rw [hfun, partialDeriv_mul j (by fun_prop) hd,
    partialDeriv_signedOrAbsRpow_comp j (by fun_prop) hx2,
    partialDeriv_coord3, partialDeriv_coord3]
  revert j; rw [fin3_forall]; refine ⟨?_, ?_, ?_⟩ <;> simp

private lemma partialDeriv_lv3DPhi1_2_of_c_eq_one (a : ℝ) (j : Fin 3) (x : Fin 3 → ℝ) :
    partialDeriv j (fun y ↦ lv3DPhi1 a 1 y 2) x =
      if j = 0 then x 2 else if j = 1 then 0 else x 0 := by
  have hfun : (fun y ↦ lv3DPhi1 a 1 y 2) = fun y ↦ y 0 * y 2 :=
    funext fun y ↦ by simp [signedOrAbsRpow_one]
  rw [hfun, partialDeriv_mul j (by fun_prop) (by fun_prop),
    partialDeriv_coord3, partialDeriv_coord3]
  revert j; rw [fin3_forall]; refine ⟨?_, ?_, ?_⟩ <;> simp

/-- Scaled adjugate pullback identity for Case 1 on `{x : Fin 3 → ℝ | 0 < x 2}`. -/
theorem lv3DR1_smul_adjugate_lv3DPhi1_mulVec {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {x : Fin 3 → ℝ} (hx2 : 0 < x 2) :
    lv3DR1 c x •
        ((coordJacobianMatrix (lv3DPhi1 a c) x).adjugate *ᵥ lv3DG1 a (lv3DPhi1 a c x)) =
      lv3DField a c x := by
  have hpow : signedOrAbsRpow (1 - c) (x 2) * signedOrAbsRpow c (x 2) = x 2 := by
    rw [signedOrAbsRpow_eq_rpow_of_pos hx2, signedOrAbsRpow_eq_rpow_of_pos hx2,
      ← Real.rpow_add hx2, sub_add_cancel, Real.rpow_one]
  have ha0 : a ≠ 0 := ha.ne'; have hc0 : c ≠ 0 := hc.ne'; have hx20 : x 2 ≠ 0 := hx2.ne'
  rw [adjugate_coordJacobianMatrix_three_mulVec]
  simp only [partialDeriv_lv3DPhi1_0, partialDeriv_lv3DPhi1_1,
    partialDeriv_lv3DPhi1_2_of_ne a c _ hx20]
  ext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases hi with rfl | rfl | rfl <;>
    simp only [lv3DR1_def, lv3DPhi1_def, lv3DG1_def, lv3DField_def, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, ↓reduceIte, fin3_ne_01, fin3_ne_10, fin3_ne_20, fin3_ne_21]
  · have h : 1 / c * signedOrAbsRpow (1 - c) (x 2) *
        ((1 * (x 0 * (c * signedOrAbsRpow c (x 2) / x 2)) - 0 * 0) * 0 +
          (a * c * 0 - c * (x 0 * (c * signedOrAbsRpow c (x 2) / x 2))) * x 1 +
          (c * 0 - a * c * 1) * (-(x 0 * signedOrAbsRpow c (x 2)) / a)) =
        (signedOrAbsRpow (1 - c) (x 2) * signedOrAbsRpow c (x 2)) *
          (x 0 * (x 2 - c * x 1) / x 2) := by field_simp; ring
    rw [h, hpow]; field_simp
  · have h : 1 / c * signedOrAbsRpow (1 - c) (x 2) *
        ((0 * signedOrAbsRpow c (x 2) -
            0 * (x 0 * (c * signedOrAbsRpow c (x 2) / x 2))) * 0 +
          (1 * (x 0 * (c * signedOrAbsRpow c (x 2) / x 2)) -
            a * c * signedOrAbsRpow c (x 2)) * x 1 +
          (a * c * 0 - 1 * 0) * (-(x 0 * signedOrAbsRpow c (x 2)) / a)) =
        (signedOrAbsRpow (1 - c) (x 2) * signedOrAbsRpow c (x 2)) *
          (x 1 * (x 0 - a * x 2) / x 2) := by field_simp; ring
    rw [h, hpow]; field_simp
  · have h : 1 / c * signedOrAbsRpow (1 - c) (x 2) *
        ((0 * 0 - 1 * signedOrAbsRpow c (x 2)) * 0 +
          (c * signedOrAbsRpow c (x 2) - 1 * 0) * x 1 +
          (1 * 1 - c * 0) * (-(x 0 * signedOrAbsRpow c (x 2)) / a)) =
        (signedOrAbsRpow (1 - c) (x 2) * signedOrAbsRpow c (x 2)) *
          (x 1 - x 0 / (a * c)) := by field_simp; ring
    rw [h, hpow]

/-- When `c = 1`, the adjugate pullback identity for Case 1 holds globally on `Set.univ`. -/
theorem lv3DR1_smul_adjugate_lv3DPhi1_mulVec_of_c_eq_one {a : ℝ} (ha : 0 < a) (x : Fin 3 → ℝ) :
    lv3DR1 1 x •
        ((coordJacobianMatrix (lv3DPhi1 a 1) x).adjugate *ᵥ lv3DG1 a (lv3DPhi1 a 1 x)) =
      lv3DField a 1 x := by
  have ha0 : a ≠ 0 := ha.ne'
  have hs0 : signedOrAbsRpow 0 (x 2) = 1 := by simpa using signedOrAbsRpow_of_nat 0 (x 2)
  rw [adjugate_coordJacobianMatrix_three_mulVec]
  simp only [partialDeriv_lv3DPhi1_0, partialDeriv_lv3DPhi1_1,
    partialDeriv_lv3DPhi1_2_of_c_eq_one]
  ext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases hi with rfl | rfl | rfl <;>
    (simp only [lv3DR1_def, lv3DPhi1_def, lv3DG1_def, lv3DField_def, Pi.smul_apply, smul_eq_mul,
      signedOrAbsRpow_one, sub_self, hs0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, fin3_ne_01,
      fin3_ne_10, fin3_ne_20, fin3_ne_21]; field_simp; ring)

/-- Explicit Jacobian determinant of `lv3DPhi1 a c` away from `{x 2 = 0}`. -/
theorem det_coordJacobianMatrix_lv3DPhi1 (a c : ℝ) {x : Fin 3 → ℝ} (hx2 : x 2 ≠ 0) :
    (coordJacobianMatrix (lv3DPhi1 a c) x).det =
      c * x 0 * signedOrAbsRpow c (x 2) / x 2 - a * c * signedOrAbsRpow c (x 2) := by
  rw [Matrix.det_fin_three]
  simp only [coordJacobianMatrix_apply, partialDeriv_lv3DPhi1_0, partialDeriv_lv3DPhi1_1,
    partialDeriv_lv3DPhi1_2_of_ne a c _ hx2]
  split_ifs <;> first | omega | (field_simp; ring)

/-- Explicit Jacobian determinant of `lv3DPhi1 a 1` everywhere on `Set.univ`. -/
theorem det_coordJacobianMatrix_lv3DPhi1_of_c_eq_one (a : ℝ) (x : Fin 3 → ℝ) :
    (coordJacobianMatrix (lv3DPhi1 a 1) x).det = x 0 - a * x 2 := by
  rw [Matrix.det_fin_three]
  simp only [coordJacobianMatrix_apply, partialDeriv_lv3DPhi1_0, partialDeriv_lv3DPhi1_1,
    partialDeriv_lv3DPhi1_2_of_c_eq_one]
  split_ifs <;> first | omega | ring

/-- For `1 ≤ c`, the coordinate map `lv3DPhi1 a c` preserves dimension on `Set.univ`. -/
theorem preservesDimensionOn_lv3DPhi1 (a : ℝ) {c : ℝ} (hc : 1 ≤ c) :
    PreservesDimensionOn (lv3DPhi1 a c) Set.univ := by
  have hPhi_c1 : ContDiffOn ℝ 1 (lv3DPhi1 a c) Set.univ := by
    rw [contDiffOn_pi]; intro i; fin_cases i
    · dsimp [lv3DPhi1]
      exact (((contDiff_const.mul (contDiff_coord3_nat 1 2)).add
        (contDiff_const.mul (contDiff_coord3_nat 1 1))).add
        (contDiff_coord3_nat 1 0)).contDiffOn
    · exact (contDiff_coord3_nat 1 1).contDiffOn
    · exact ((contDiff_coord3_nat 1 0).mul
        ((contDiff_signedOrAbsRpow_of_le (n := 1) (by exact_mod_cast hc)).comp
          (contDiff_coord3_nat 1 2))).contDiffOn
  let W : Set (Fin 3 → ℝ) := {x : Fin 3 → ℝ | x 2 ≠ 0} ∩ {x : Fin 3 → ℝ | x 0 - a * x 2 ≠ 0}
  have hW : IsFullMeasureOpenOn W Set.univ :=
    isFullMeasureOpenOn_inter3 (isFullMeasureOpenOn_coord_ne_zero3 2)
      (isFullMeasureOpenOn_sub_mul_ne_zero3 0 2 (by decide) a)
  have hc0 : c ≠ 0 := (lt_of_lt_of_le zero_lt_one hc).ne'
  refine preservesDimensionOn_of_det_coordJacobianMatrix_ne_zero le_rfl hPhi_c1 hW ?_
  rintro x ⟨(hx2 : x 2 ≠ 0), (hxa : x 0 - a * x 2 ≠ 0)⟩
  rw [det_coordJacobianMatrix_lv3DPhi1 a c hx2]
  have hs0 : signedOrAbsRpow c (x 2) ≠ 0 := signedOrAbsRpow_ne_zero hx2
  have hfac :
      c * x 0 * signedOrAbsRpow c (x 2) / x 2 - a * c * signedOrAbsRpow c (x 2) =
        (c * signedOrAbsRpow c (x 2) / x 2) * (x 0 - a * x 2) := by field_simp
  rw [hfac]
  exact mul_ne_zero (div_ne_zero (mul_ne_zero hc0 hs0) hx2) hxa

end Case1

/-! ### Case 2 (`0 < c < 1`): integrating factor `lv3DR2`, map `lv3DPhi2`, and `lv3DG2` -/

section Case2

/-- Inverse integrating factor `R(x, y, z) = x^{1 - 1 / c}` for `0 < c < 1`. -/
@[expose, nolint defsWithUnderscore] noncomputable def lv3DR2 (c : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  signedOrAbsRpow (1 - 1 / c) (x 0)

/-- Definitional equality for `lv3DR2`. -/
theorem lv3DR2_def (c : ℝ) (x : Fin 3 → ℝ) :
    lv3DR2 c x = signedOrAbsRpow (1 - 1 / c) (x 0) := rfl

/-- Evaluation of `lv3DR2`. -/
@[simp, grind =]
theorem lv3DR2_apply (c : ℝ) (x : Fin 3 → ℝ) :
    lv3DR2 c x = signedOrAbsRpow (1 - 1 / c) (x 0) := rfl

/-- Coordinate map `Φ(x, y, z) = (a c z + c y + x, y, x^{1 / c} z)` for `0 < c < 1`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lv3DPhi2 (a c : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a * c * x 2 + c * x 1 + x 0, x 1, signedOrAbsRpow (1 / c) (x 0) * x 2]

/-- Definitional equality for `lv3DPhi2`. -/
theorem lv3DPhi2_def (a c : ℝ) (x : Fin 3 → ℝ) :
    lv3DPhi2 a c x = ![a * c * x 2 + c * x 1 + x 0, x 1, signedOrAbsRpow (1 / c) (x 0) * x 2] := rfl

/-- Evaluation of `lv3DPhi2`. -/
@[simp, grind =]
theorem lv3DPhi2_apply (a c : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    lv3DPhi2 a c x i =
      ![a * c * x 2 + c * x 1 + x 0, x 1, signedOrAbsRpow (1 / c) (x 0) * x 2] i := rfl

/-- Reduced vector field `G(u, v, w) = (0, v, -w / (a c))` for `0 < c < 1`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lv3DG2 (a c : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![0, u 1, -u 2 / (a * c)]

/-- Definitional equality for `lv3DG2`. -/
theorem lv3DG2_def (a c : ℝ) (u : Fin 3 → ℝ) : lv3DG2 a c u = ![0, u 1, -u 2 / (a * c)] := rfl

/-- Evaluation of `lv3DG2`. -/
@[simp, grind =]
theorem lv3DG2_apply (a c : ℝ) (u : Fin 3 → ℝ) (i : Fin 3) :
    lv3DG2 a c u i = ![0, u 1, -u 2 / (a * c)] i := rfl

private lemma partialDeriv_lv3DPhi2_0 (a c : ℝ) (j : Fin 3) (x : Fin 3 → ℝ) :
    partialDeriv j (fun y ↦ lv3DPhi2 a c y 0) x =
      if j = 0 then 1 else if j = 1 then c else a * c :=
  partialDeriv_lv3DPhi1_0 a c j x

private lemma partialDeriv_lv3DPhi2_1 (a c : ℝ) (j : Fin 3) (x : Fin 3 → ℝ) :
    partialDeriv j (fun y ↦ lv3DPhi2 a c y 1) x = if j = 1 then 1 else 0 :=
  partialDeriv_coord3 j 1 x

private lemma partialDeriv_lv3DPhi2_2_of_ne (a c : ℝ) (j : Fin 3) {x : Fin 3 → ℝ} (hx0 : x 0 ≠ 0) :
    partialDeriv j (fun y ↦ lv3DPhi2 a c y 2) x =
      if j = 0 then ((1 / c) * signedOrAbsRpow (1 / c) (x 0) / x 0) * x 2
      else if j = 1 then 0
      else signedOrAbsRpow (1 / c) (x 0) := by
  have hfun : (fun y ↦ lv3DPhi2 a c y 2) = fun y ↦ signedOrAbsRpow (1 / c) (y 0) * y 2 := rfl
  have hx0d : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y 0) x := by fun_prop
  have hd : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ signedOrAbsRpow (1 / c) (y 0)) x :=
    DifferentiableAt.comp (g := signedOrAbsRpow (1 / c)) x
      (hasDerivAt_signedOrAbsRpow_of_ne hx0).differentiableAt hx0d
  rw [hfun, partialDeriv_mul j hd (by fun_prop),
    partialDeriv_signedOrAbsRpow_comp j (by fun_prop) hx0,
    partialDeriv_coord3, partialDeriv_coord3]
  revert j; rw [fin3_forall]; refine ⟨?_, ?_, ?_⟩ <;> simp

/-- Scaled adjugate pullback identity for Case 2 on `{x : Fin 3 → ℝ | 0 < x 0}`. -/
theorem lv3DR2_smul_adjugate_lv3DPhi2_mulVec {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {x : Fin 3 → ℝ} (hx0 : 0 < x 0) :
    lv3DR2 c x •
        ((coordJacobianMatrix (lv3DPhi2 a c) x).adjugate *ᵥ lv3DG2 a c (lv3DPhi2 a c x)) =
      lv3DField a c x := by
  have hpow : signedOrAbsRpow (1 - 1 / c) (x 0) * signedOrAbsRpow (1 / c) (x 0) = x 0 := by
    rw [signedOrAbsRpow_eq_rpow_of_pos hx0, signedOrAbsRpow_eq_rpow_of_pos hx0,
      ← Real.rpow_add hx0, sub_add_cancel, Real.rpow_one]
  have ha0 : a ≠ 0 := ha.ne'; have hc0 : c ≠ 0 := hc.ne'; have hx00 : x 0 ≠ 0 := hx0.ne'
  rw [adjugate_coordJacobianMatrix_three_mulVec]
  simp only [partialDeriv_lv3DPhi2_0, partialDeriv_lv3DPhi2_1,
    partialDeriv_lv3DPhi2_2_of_ne a c _ hx00]
  ext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases hi with rfl | rfl | rfl <;>
    simp only [lv3DR2_def, lv3DPhi2_def, lv3DG2_def, lv3DField_def, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, ↓reduceIte, fin3_ne_01, fin3_ne_10, fin3_ne_20, fin3_ne_21]
  · have h : signedOrAbsRpow (1 - 1 / c) (x 0) *
        ((1 * signedOrAbsRpow (1 / c) (x 0) - 0 * 0) * 0 +
          (a * c * 0 - c * signedOrAbsRpow (1 / c) (x 0)) * x 1 +
          (c * 0 - a * c * 1) * (-(signedOrAbsRpow (1 / c) (x 0) * x 2) / (a * c))) =
        (signedOrAbsRpow (1 - 1 / c) (x 0) * signedOrAbsRpow (1 / c) (x 0)) *
          (x 2 - c * x 1) := by field_simp; ring
    rw [h, hpow]
  · have h : signedOrAbsRpow (1 - 1 / c) (x 0) *
        ((0 * (1 / c * signedOrAbsRpow (1 / c) (x 0) / x 0 * x 2) -
            0 * signedOrAbsRpow (1 / c) (x 0)) * 0 +
          (1 * signedOrAbsRpow (1 / c) (x 0) -
            a * c * (1 / c * signedOrAbsRpow (1 / c) (x 0) / x 0 * x 2)) * x 1 +
          (a * c * 0 - 1 * 0) * (-(signedOrAbsRpow (1 / c) (x 0) * x 2) / (a * c))) =
        (signedOrAbsRpow (1 - 1 / c) (x 0) * signedOrAbsRpow (1 / c) (x 0)) *
          (x 1 * (x 0 - a * x 2) / x 0) := by field_simp; ring
    rw [h, hpow]; field_simp
  · have h : signedOrAbsRpow (1 - 1 / c) (x 0) *
        ((0 * 0 - 1 * (1 / c * signedOrAbsRpow (1 / c) (x 0) / x 0 * x 2)) * 0 +
          (c * (1 / c * signedOrAbsRpow (1 / c) (x 0) / x 0 * x 2) - 1 * 0) * x 1 +
          (1 * 1 - c * 0) * (-(signedOrAbsRpow (1 / c) (x 0) * x 2) / (a * c))) =
        (signedOrAbsRpow (1 - 1 / c) (x 0) * signedOrAbsRpow (1 / c) (x 0)) *
          (x 2 * (x 1 - x 0 / (a * c)) / x 0) := by field_simp; ring
    rw [h, hpow]; field_simp

/-- Explicit Jacobian determinant of `lv3DPhi2 a c` away from `{x 0 = 0}` for `c ≠ 0`. -/
theorem det_coordJacobianMatrix_lv3DPhi2 (a : ℝ) {c : ℝ} (hc : c ≠ 0)
    {x : Fin 3 → ℝ} (hx0 : x 0 ≠ 0) :
    (coordJacobianMatrix (lv3DPhi2 a c) x).det =
      signedOrAbsRpow (1 / c) (x 0) - a * signedOrAbsRpow (1 / c) (x 0) * x 2 / x 0 := by
  rw [Matrix.det_fin_three]
  simp only [coordJacobianMatrix_apply, partialDeriv_lv3DPhi2_0, partialDeriv_lv3DPhi2_1,
    partialDeriv_lv3DPhi2_2_of_ne a c _ hx0]
  split_ifs <;> first | omega | (field_simp; ring)

/-- For `0 < c < 1`, the coordinate map `lv3DPhi2 a c` preserves dimension on `Set.univ`. -/
theorem preservesDimensionOn_lv3DPhi2 (a : ℝ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    PreservesDimensionOn (lv3DPhi2 a c) Set.univ := by
  have h1c : (1 : ℝ) ≤ 1 / c := one_le_one_div hc0 hc1.le
  have hPhi_c1 : ContDiffOn ℝ 1 (lv3DPhi2 a c) Set.univ := by
    rw [contDiffOn_pi]; intro i; fin_cases i
    · dsimp [lv3DPhi2]
      exact (((contDiff_const.mul (contDiff_coord3_nat 1 2)).add
        (contDiff_const.mul (contDiff_coord3_nat 1 1))).add
        (contDiff_coord3_nat 1 0)).contDiffOn
    · exact (contDiff_coord3_nat 1 1).contDiffOn
    · exact (((contDiff_signedOrAbsRpow_of_le (n := 1) (by exact_mod_cast h1c)).comp
        (contDiff_coord3_nat 1 0)).mul (contDiff_coord3_nat 1 2)).contDiffOn
  let W : Set (Fin 3 → ℝ) := {x : Fin 3 → ℝ | x 0 ≠ 0} ∩ {x : Fin 3 → ℝ | x 0 - a * x 2 ≠ 0}
  have hW : IsFullMeasureOpenOn W Set.univ :=
    isFullMeasureOpenOn_inter3 (isFullMeasureOpenOn_coord_ne_zero3 0)
      (isFullMeasureOpenOn_sub_mul_ne_zero3 0 2 (by decide) a)
  refine preservesDimensionOn_of_det_coordJacobianMatrix_ne_zero le_rfl hPhi_c1 hW ?_
  rintro x ⟨(hx0 : x 0 ≠ 0), (hxa : x 0 - a * x 2 ≠ 0)⟩
  rw [det_coordJacobianMatrix_lv3DPhi2 a hc0.ne' hx0]
  have ht0 : signedOrAbsRpow (1 / c) (x 0) ≠ 0 := signedOrAbsRpow_ne_zero hx0
  have hfac :
      signedOrAbsRpow (1 / c) (x 0) - a * signedOrAbsRpow (1 / c) (x 0) * x 2 / x 0 =
        (signedOrAbsRpow (1 / c) (x 0) / x 0) * (x 0 - a * x 2) := by field_simp
  rw [hfac]
  exact mul_ne_zero (div_ne_zero ht0 hx0) hxa

end Case2

/-! ### Reduced first integrals `I₁, I₂` for `lv3DG1` and `lv3DG2` (lines 1086–1110) -/

section ReducedFirstIntegrals

/-- First polynomial first integral `I₁(u, v, w) = u` of `lv3DG1` and `lv3DG2`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lv3DI1 : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0

/-- Definitional equality for `lv3DI1`. -/
theorem lv3DI1_def : lv3DI1 = MvPolynomial.X 0 := rfl

/-- Evaluation of `lv3DI1`. -/
@[simp, grind =]
theorem eval_lv3DI1 (u : Fin 3 → ℝ) : MvPolynomial.eval u lv3DI1 = u 0 := by simp [lv3DI1_def]

private lemma grad_eval_lv3DI1 (u : Fin 3 → ℝ) :
    grad (fun v : Fin 3 → ℝ ↦ MvPolynomial.eval v lv3DI1) u = ![1, 0, 0] := by
  have hev : (fun v : Fin 3 → ℝ ↦ MvPolynomial.eval v lv3DI1) = fun v ↦ v 0 := funext eval_lv3DI1
  rw [hev]; refine grad_eq_of_partialDeriv3 ?_ ?_ ?_ <;> (rw [partialDeriv_coord3]; simp)

/-- `lv3DI1` is a polynomial first integral of `lv3DG1 a` on `Set.univ`. -/
theorem lv3DI1_isPolynomiallyFirstIntegralOn_lv3DG1 (a : ℝ) :
    IsPolynomiallyFirstIntegralOn (lv3DG1 a) lv3DI1 Set.univ := by
  refine isPolynomiallyFirstIntegralOn_of_grad_ne_zero isOpen_univ
    (isFullMeasureOpenOn_self isOpen_univ) (fun u _ h0 ↦ ?_) (fun u _ ↦ ?_)
  · have h := congrFun h0 0; rw [grad_eval_lv3DI1] at h; simp at h
  · rw [grad_eval_lv3DI1, lv3DG1_def]; simp [dotProduct, Fin.sum_univ_three]

/-- `lv3DI1` is a polynomial first integral of `lv3DG2 a c` on `Set.univ`. -/
theorem lv3DI1_isPolynomiallyFirstIntegralOn_lv3DG2 (a c : ℝ) :
    IsPolynomiallyFirstIntegralOn (lv3DG2 a c) lv3DI1 Set.univ := by
  refine isPolynomiallyFirstIntegralOn_of_grad_ne_zero isOpen_univ
    (isFullMeasureOpenOn_self isOpen_univ) (fun u _ h0 ↦ ?_) (fun u _ ↦ ?_)
  · have h := congrFun h0 0; rw [grad_eval_lv3DI1] at h; simp at h
  · rw [grad_eval_lv3DI1, lv3DG2_def]; simp [dotProduct, Fin.sum_univ_three]

/-- Second reduced first integral `I₂(u, v, w) = v w^a` for `c ≥ 1`, `a ≥ 1`. -/
@[expose, nolint defsWithUnderscore] noncomputable def lv3DI2GeGe (a : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  u 1 * signedOrAbsRpow a (u 2)

/-- Definitional equality for `lv3DI2GeGe`. -/
theorem lv3DI2_ge_ge_def (a : ℝ) (u : Fin 3 → ℝ) :
    lv3DI2GeGe a u = u 1 * signedOrAbsRpow a (u 2) := rfl

/-- Evaluation of `lv3DI2GeGe`. -/
@[simp, grind =]
theorem lv3DI2_ge_ge_apply (a : ℝ) (u : Fin 3 → ℝ) :
    lv3DI2GeGe a u = u 1 * signedOrAbsRpow a (u 2) := rfl

/-- For `1 ≤ a`, `lv3DI2GeGe a` is a `C^{⌊a⌋}` first integral of `lv3DG1 a` on `Set.univ`. -/
theorem lv3DI2_ge_ge_isFirstIntegralOn {a : ℝ} (ha : 1 ≤ a) :
    IsFirstIntegralOn (Nat.floor a) (lv3DG1 a) (lv3DI2GeGe a) Set.univ := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hβ : 1 ≤ Nat.floor a := Nat.le_floor (by exact_mod_cast ha)
  have hfun : lv3DI2GeGe a = fun u ↦ signedOrAbsRpow 1 (u 1) * signedOrAbsRpow a (u 2) :=
    funext fun u ↦ by simp [signedOrAbsRpow_one]
  rw [hfun]
  exact reduced_two_var_isFirstIntegralOn le_rfl ha ha0.ne' (by rw [div_self ha0.ne']) hβ
    (contDiff_two_var_rpow (contDiff_signedOrAbsRpow_one_nat _)
      (contDiff_signedOrAbsRpow_of_le (Nat.floor_le ha0.le))) (fun _ ↦ rfl)

/-- Second reduced first integral `I₂(u, v, w) = v^{1 / a} w` for `c ≥ 1`, `0 < a < 1`. -/
@[expose, nolint defsWithUnderscore] noncomputable def lv3DI2GeLt (a : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  signedOrAbsRpow (1 / a) (u 1) * u 2

/-- Definitional equality for `lv3DI2GeLt`. -/
theorem lv3DI2_ge_lt_def (a : ℝ) (u : Fin 3 → ℝ) :
    lv3DI2GeLt a u = signedOrAbsRpow (1 / a) (u 1) * u 2 := rfl

/-- Evaluation of `lv3DI2GeLt`. -/
@[simp, grind =]
theorem lv3DI2_ge_lt_apply (a : ℝ) (u : Fin 3 → ℝ) :
    lv3DI2GeLt a u = signedOrAbsRpow (1 / a) (u 1) * u 2 := rfl

/-- For `0 < a < 1`, `lv3DI2GeLt a` is a `C^{⌊1 / a⌋}` first integral of `lv3DG1 a` on
`Set.univ`. -/
theorem lv3DI2_ge_lt_isFirstIntegralOn {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    IsFirstIntegralOn (Nat.floor (1 / a)) (lv3DG1 a) (lv3DI2GeLt a) Set.univ := by
  have h1a : 1 ≤ 1 / a := one_le_one_div ha0 ha1.le
  have hβ : 1 ≤ Nat.floor (1 / a) := Nat.le_floor (by exact_mod_cast h1a)
  have hfun : lv3DI2GeLt a = fun u ↦ signedOrAbsRpow (1 / a) (u 1) * signedOrAbsRpow 1 (u 2) :=
    funext fun u ↦ by simp [signedOrAbsRpow_one]
  rw [hfun]
  exact reduced_two_var_isFirstIntegralOn h1a le_rfl ha0.ne' rfl hβ
    (contDiff_two_var_rpow (contDiff_signedOrAbsRpow_of_le (Nat.floor_le (by positivity)))
      (contDiff_signedOrAbsRpow_one_nat _)) (fun _ ↦ rfl)

/-- Second reduced first integral `I₂(u, v, w) = v^{1 / c} w^a` for `0 < c < 1`, `a ≥ 1`. -/
@[expose, nolint defsWithUnderscore] noncomputable def lv3DI2LtGe (a c : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  signedOrAbsRpow (1 / c) (u 1) * signedOrAbsRpow a (u 2)

/-- Definitional equality for `lv3DI2LtGe`. -/
theorem lv3DI2_lt_ge_def (a c : ℝ) (u : Fin 3 → ℝ) :
    lv3DI2LtGe a c u = signedOrAbsRpow (1 / c) (u 1) * signedOrAbsRpow a (u 2) := rfl

/-- Evaluation of `lv3DI2LtGe`. -/
@[simp, grind =]
theorem lv3DI2_lt_ge_apply (a c : ℝ) (u : Fin 3 → ℝ) :
    lv3DI2LtGe a c u = signedOrAbsRpow (1 / c) (u 1) * signedOrAbsRpow a (u 2) := rfl

/-- For `0 < c < 1` and `1 ≤ a`, `lv3DI2LtGe a c` is a `C^{min ⌊a⌋ ⌊1 / c⌋}` first integral of
`lv3DG2 a c` on `Set.univ`. -/
theorem lv3DI2_lt_ge_isFirstIntegralOn {a c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (ha : 1 ≤ a) :
    IsFirstIntegralOn (min (Nat.floor a) (Nat.floor (1 / c))) (lv3DG2 a c)
      (lv3DI2LtGe a c) Set.univ := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have h1c : 1 ≤ 1 / c := one_le_one_div hc0 hc1.le
  have hβ : 1 ≤ min (Nat.floor a) (Nat.floor (1 / c)) :=
    le_min (Nat.le_floor (by exact_mod_cast ha)) (Nat.le_floor (by exact_mod_cast h1c))
  have hk1 : ((min (Nat.floor a) (Nat.floor (1 / c)) : ℕ) : ℝ) ≤ 1 / c :=
    le_trans (Nat.cast_le.mpr (min_le_right _ _)) (Nat.floor_le (by positivity))
  have hk2 : ((min (Nat.floor a) (Nat.floor (1 / c)) : ℕ) : ℝ) ≤ a :=
    le_trans (Nat.cast_le.mpr (min_le_left _ _)) (Nat.floor_le ha0.le)
  exact reduced_two_var_isFirstIntegralOn h1c ha (mul_ne_zero ha0.ne' hc0.ne') (by field_simp) hβ
    (contDiff_two_var_rpow (contDiff_signedOrAbsRpow_of_le hk1)
      (contDiff_signedOrAbsRpow_of_le hk2)) (fun _ ↦ rfl)

/-- Second reduced first integral `I₂(u, v, w) = v^{1 / (a c)} w` for `0 < c < 1`, `0 < a < 1`. -/
@[expose, nolint defsWithUnderscore] noncomputable def lv3DI2LtLt (a c : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  signedOrAbsRpow (1 / (a * c)) (u 1) * u 2

/-- Definitional equality for `lv3DI2LtLt`. -/
theorem lv3DI2_lt_lt_def (a c : ℝ) (u : Fin 3 → ℝ) :
    lv3DI2LtLt a c u = signedOrAbsRpow (1 / (a * c)) (u 1) * u 2 := rfl

/-- Evaluation of `lv3DI2LtLt`. -/
@[simp, grind =]
theorem lv3DI2_lt_lt_apply (a c : ℝ) (u : Fin 3 → ℝ) :
    lv3DI2LtLt a c u = signedOrAbsRpow (1 / (a * c)) (u 1) * u 2 := rfl

/-- For `0 < c < 1` and `0 < a < 1`, `lv3DI2LtLt a c` is a `C^{⌊1 / (a c)⌋}` first integral of
`lv3DG2 a c` on `Set.univ`. -/
theorem lv3DI2_lt_lt_isFirstIntegralOn {a c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (ha0 : 0 < a) (ha1 : a < 1) :
    IsFirstIntegralOn (Nat.floor (1 / (a * c))) (lv3DG2 a c) (lv3DI2LtLt a c) Set.univ := by
  have hac0 : 0 < a * c := mul_pos ha0 hc0
  have hac1 : a * c < 1 := by
    calc a * c < 1 * c := mul_lt_mul_of_pos_right ha1 hc0
      _ = c := one_mul c
      _ < 1 := hc1
  have h1ac : 1 ≤ 1 / (a * c) := one_le_one_div hac0 hac1.le
  have hβ : 1 ≤ Nat.floor (1 / (a * c)) := Nat.le_floor (by exact_mod_cast h1ac)
  have hfun :
      lv3DI2LtLt a c = fun u ↦ signedOrAbsRpow (1 / (a * c)) (u 1) * signedOrAbsRpow 1 (u 2) :=
    funext fun u ↦ by simp [signedOrAbsRpow_one]
  rw [hfun]
  exact reduced_two_var_isFirstIntegralOn h1ac le_rfl hac0.ne' rfl hβ
    (contDiff_two_var_rpow (contDiff_signedOrAbsRpow_of_le (Nat.floor_le (by positivity)))
      (contDiff_signedOrAbsRpow_one_nat _)) (fun _ ↦ rfl)

end ReducedFirstIntegrals

/-! ### Global first integrals and complete integrability on `Set.univ` (lines 1124–1152) -/

section GlobalIntegrability

/-- Linear polynomial first integral `H₁(x, y, z) = x + c y + a c z` of `lv3DField a c`. -/
@[expose, nolint defsWithUnderscore] noncomputable def lv3DH1 (a c : ℝ) : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1 +
    MvPolynomial.C (a * c) * MvPolynomial.X 2

/-- Definitional equality for `lv3DH1`. -/
theorem lv3DH1_def (a c : ℝ) :
    lv3DH1 a c = MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1 +
      MvPolynomial.C (a * c) * MvPolynomial.X 2 := rfl

/-- Evaluation of `lv3DH1`. -/
@[simp, grind =]
theorem eval_lv3DH1 (a c : ℝ) (x : Fin 3 → ℝ) :
    MvPolynomial.eval x (lv3DH1 a c) = x 0 + c * x 1 + a * c * x 2 := by simp [lv3DH1_def]

private lemma grad_eval_lv3DH1 (a c : ℝ) (x : Fin 3 → ℝ) :
    grad (fun y : Fin 3 → ℝ ↦ MvPolynomial.eval y (lv3DH1 a c)) x = ![1, c, a * c] := by
  have hev : (fun y : Fin 3 → ℝ ↦ MvPolynomial.eval y (lv3DH1 a c)) =
      fun y ↦ y 0 + c * y 1 + a * c * y 2 := funext (eval_lv3DH1 a c)
  rw [hev]
  refine grad_eq_of_partialDeriv3 ?_ ?_ ?_ <;>
    (rw [partialDeriv_add _ (by fun_prop) (by fun_prop),
      partialDeriv_add _ (by fun_prop) (by fun_prop), partialDeriv_const_mul,
      partialDeriv_const_mul, partialDeriv_coord3, partialDeriv_coord3, partialDeriv_coord3]; simp)

/-- `lv3DH1 a c` is always a polynomial first integral of `lv3DField a c` on `Set.univ` for
`0 < a`, `0 < c`. -/
theorem lv3DH1_isPolynomiallyFirstIntegralOn {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    IsPolynomiallyFirstIntegralOn (lv3DField a c) (lv3DH1 a c) Set.univ := by
  have hac0 : a * c ≠ 0 := mul_ne_zero ha.ne' hc.ne'
  refine isPolynomiallyFirstIntegralOn_of_grad_ne_zero isOpen_univ
    (isFullMeasureOpenOn_self isOpen_univ) (fun x _ h0 ↦ ?_) (fun x _ ↦ ?_)
  · have h := congrFun h0 0; rw [grad_eval_lv3DH1] at h; simp at h
  · rw [grad_eval_lv3DH1, lv3DField_def]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp; ring

/-- Polynomial second first integral `H₂(x, y, z) = x^{p q₁} y^{q q₁} z^{p p₁}` for rational
`a = p / q` and `c = p₁ / q₁`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lv3DH2Poly (p q p₁ q₁ : ℕ) : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.X 0 ^ (p * q₁) * MvPolynomial.X 1 ^ (q * q₁) * MvPolynomial.X 2 ^ (p * p₁)

/-- Definitional equality for `lv3DH2Poly`. -/
theorem lv3DH2Poly_def (p q p₁ q₁ : ℕ) :
    lv3DH2Poly p q p₁ q₁ =
      MvPolynomial.X 0 ^ (p * q₁) * MvPolynomial.X 1 ^ (q * q₁) * MvPolynomial.X 2 ^ (p * p₁) :=
  rfl

/-- Evaluation of `lv3DH2Poly`. -/
@[simp, grind =]
theorem eval_lv3DH2Poly (p q p₁ q₁ : ℕ) (x : Fin 3 → ℝ) :
    MvPolynomial.eval x (lv3DH2Poly p q p₁ q₁) =
      x 0 ^ (p * q₁) * x 1 ^ (q * q₁) * x 2 ^ (p * p₁) := by simp [lv3DH2Poly_def]

private lemma partialDeriv_coord_pow3 (i j : Fin 3) (m : ℕ) (x : Fin 3 → ℝ) :
    partialDeriv j (fun y : Fin 3 → ℝ ↦ y i ^ m) x =
      if j = i then (m : ℝ) * x i ^ (m - 1) else 0 := by
  have hcomp :
      (fun y : Fin 3 → ℝ ↦ y i ^ m) = (fun t : ℝ ↦ t ^ m) ∘ (fun y : Fin 3 → ℝ ↦ y i) := rfl
  rw [hcomp, partialDeriv_comp_real j (hasDerivAt_pow m (x i)).differentiableAt (by fun_prop),
    (hasDerivAt_pow m (x i)).deriv, partialDeriv_coord3]
  split_ifs with hji
  · subst hji; simp
  · simp

private lemma grad_eval_lv3DH2Poly (p q p₁ q₁ : ℕ) (x : Fin 3 → ℝ) :
    grad (fun y : Fin 3 → ℝ ↦ MvPolynomial.eval y (lv3DH2Poly p q p₁ q₁)) x =
      ![((p * q₁ : ℕ) : ℝ) * x 0 ^ (p * q₁ - 1) * x 1 ^ (q * q₁) * x 2 ^ (p * p₁),
        x 0 ^ (p * q₁) * (((q * q₁ : ℕ) : ℝ) * x 1 ^ (q * q₁ - 1)) * x 2 ^ (p * p₁),
        x 0 ^ (p * q₁) * x 1 ^ (q * q₁) * (((p * p₁ : ℕ) : ℝ) * x 2 ^ (p * p₁ - 1))] := by
  have hev : (fun y : Fin 3 → ℝ ↦ MvPolynomial.eval y (lv3DH2Poly p q p₁ q₁)) =
      fun y ↦ (y 0 ^ (p * q₁) * y 1 ^ (q * q₁)) * y 2 ^ (p * p₁) :=
    funext (eval_lv3DH2Poly p q p₁ q₁)
  rw [hev]
  refine grad_eq_of_partialDeriv3 ?_ ?_ ?_ <;>
    (rw [partialDeriv_mul _ (by fun_prop) (by fun_prop),
      partialDeriv_mul _ (by fun_prop) (by fun_prop),
      partialDeriv_coord_pow3, partialDeriv_coord_pow3, partialDeriv_coord_pow3]; simp)

/-- For rational `a = p / q` and `c = p₁ / q₁` (`1 ≤ p, q, p₁, q₁`), `lv3DH2Poly p q p₁ q₁` is a
polynomial first integral of `lv3DField a c` on `Set.univ`. -/
theorem lv3DH2Poly_isPolynomiallyFirstIntegralOn {a c : ℝ} {p q p₁ q₁ : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hp₁ : 1 ≤ p₁) (hq₁ : 1 ≤ q₁)
    (ha : a = (p : ℝ) / q) (hc : c = (p₁ : ℝ) / q₁) :
    IsPolynomiallyFirstIntegralOn (lv3DField a c) (lv3DH2Poly p q p₁ q₁) Set.univ := by
  have hA : p * q₁ ≠ 0 := (Nat.mul_pos hp hq₁).ne'
  have hB : q * q₁ ≠ 0 := (Nat.mul_pos hq hq₁).ne'
  have hC : p * p₁ ≠ 0 := (Nat.mul_pos hp hp₁).ne'
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp10 : (p₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq10 : (q₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let W : Set (Fin 3 → ℝ) :=
    ({x : Fin 3 → ℝ | x 0 ≠ 0} ∩ {x : Fin 3 → ℝ | x 1 ≠ 0}) ∩ {x : Fin 3 → ℝ | x 2 ≠ 0}
  have hW : IsFullMeasureOpenOn W Set.univ :=
    isFullMeasureOpenOn_inter3
      (isFullMeasureOpenOn_inter3 (isFullMeasureOpenOn_coord_ne_zero3 0)
        (isFullMeasureOpenOn_coord_ne_zero3 1)) (isFullMeasureOpenOn_coord_ne_zero3 2)
  refine isPolynomiallyFirstIntegralOn_of_grad_ne_zero isOpen_univ hW ?_ ?_
  · rintro x ⟨⟨(hx0 : x 0 ≠ 0), (hx1 : x 1 ≠ 0)⟩, (hx2 : x 2 ≠ 0)⟩ h0
    have hcomp0 := congrFun h0 0; rw [grad_eval_lv3DH2Poly] at hcomp0
    simp only [Matrix.cons_val_zero, Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero,
      pow_eq_zero_iff', ne_eq] at hcomp0
    rcases hcomp0 with (((hAz | ⟨hx0z, _⟩) | ⟨hx1z, _⟩) | ⟨hx2z, _⟩)
    · exact hA (mul_eq_zero.mpr hAz)
    · exact hx0 hx0z
    · exact hx1 hx1z
    · exact hx2 hx2z
  · intro x _
    rw [grad_eval_lv3DH2Poly, lv3DField_def]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hx0_pow : x 0 ^ (p * q₁ - 1) * x 0 = x 0 ^ (p * q₁) := pow_sub_one_mul hA (x 0)
    have hx1_pow : x 1 ^ (q * q₁ - 1) * x 1 = x 1 ^ (q * q₁) := pow_sub_one_mul hB (x 1)
    have hx2_pow : x 2 ^ (p * p₁ - 1) * x 2 = x 2 ^ (p * p₁) := pow_sub_one_mul hC (x 2)
    have hring :
        ((p * q₁ : ℕ) : ℝ) * x 0 ^ (p * q₁ - 1) * x 1 ^ (q * q₁) * x 2 ^ (p * p₁) *
            (x 0 * (x 2 - c * x 1)) +
          x 0 ^ (p * q₁) * (((q * q₁ : ℕ) : ℝ) * x 1 ^ (q * q₁ - 1)) * x 2 ^ (p * p₁) *
            (x 1 * (x 0 - a * x 2)) +
          x 0 ^ (p * q₁) * x 1 ^ (q * q₁) * (((p * p₁ : ℕ) : ℝ) * x 2 ^ (p * p₁ - 1)) *
            (x 2 * (x 1 - x 0 / (a * c))) =
          x 0 ^ (p * q₁ - 1) * x 1 ^ (q * q₁ - 1) * x 2 ^ (p * p₁ - 1) *
            (((p * q₁ : ℕ) : ℝ) * (x 0 * x 1 * x 2) * (x 2 - c * x 1) +
              ((q * q₁ : ℕ) : ℝ) * (x 0 * x 1 * x 2) * (x 0 - a * x 2) +
              ((p * p₁ : ℕ) : ℝ) * (x 0 * x 1 * x 2) * (x 1 - x 0 / (a * c))) := by
      conv_lhs => rw [← hx0_pow, ← hx1_pow, ← hx2_pow]
      ring
    rw [hring, ha, hc]; push_cast; field_simp; ring

/-- For rational `a = p / q` and `c = p₁ / q₁` (`1 ≤ p, q, p₁, q₁`), `lv3DField a c` is
polynomially completely integrable on `Set.univ`. -/
theorem lv3DField_isPolynomiallyCompletelyIntegrableOn_of_rat {a c : ℝ} {p q p₁ q₁ : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hp₁ : 1 ≤ p₁) (hq₁ : 1 ≤ q₁)
    (ha : a = (p : ℝ) / q) (hc : c = (p₁ : ℝ) / q₁) :
    IsPolynomiallyCompletelyIntegrableOn (lv3DField a c) Set.univ := by
  have ha0 : 0 < a := by rw [ha]; positivity
  have hc0 : 0 < c := by rw [hc]; positivity
  have hA : p * q₁ ≠ 0 := (Nat.mul_pos hp hq₁).ne'
  have hB : q * q₁ ≠ 0 := (Nat.mul_pos hq hq₁).ne'
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq10 : (q₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨![lv3DH1 a c, lv3DH2Poly p q p₁ q₁],
    Fin.forall_fin_two.mpr ⟨lv3DH1_isPolynomiallyFirstIntegralOn ha0 hc0,
      lv3DH2Poly_isPolynomiallyFirstIntegralOn hp hq hp₁ hq₁ ha hc⟩, ?_⟩
  rw [isFunctionallyIndependentOn_pi_iff]
  let W : Set (Fin 3 → ℝ) :=
    (({x : Fin 3 → ℝ | x 0 ≠ 0} ∩ {x : Fin 3 → ℝ | x 1 ≠ 0}) ∩ {x : Fin 3 → ℝ | x 2 ≠ 0}) ∩
      {x : Fin 3 → ℝ | x 0 - (a * c) * x 1 ≠ 0}
  have hW : IsFullMeasureOpenOn W Set.univ :=
    isFullMeasureOpenOn_inter3
      (isFullMeasureOpenOn_inter3
        (isFullMeasureOpenOn_inter3 (isFullMeasureOpenOn_coord_ne_zero3 0)
          (isFullMeasureOpenOn_coord_ne_zero3 1)) (isFullMeasureOpenOn_coord_ne_zero3 2))
      (isFullMeasureOpenOn_sub_mul_ne_zero3 0 1 (by decide) (a * c))
  refine ⟨W, hW, ?_⟩
  rintro x ⟨⟨⟨(hx0 : x 0 ≠ 0), (hx1 : x 1 ≠ 0)⟩, (hx2 : x 2 ≠ 0)⟩,
    (hxa : x 0 - (a * c) * x 1 ≠ 0)⟩
  have hfun : (fun j : Fin 2 ↦
      grad (fun y ↦ MvPolynomial.eval y (![lv3DH1 a c, lv3DH2Poly p q p₁ q₁] j)) x) =
      ![grad (fun y ↦ MvPolynomial.eval y (lv3DH1 a c)) x,
        grad (fun y ↦ MvPolynomial.eval y (lv3DH2Poly p q p₁ q₁)) x] := by
    ext j k; fin_cases j <;> rfl
  rw [hfun]; refine linearIndependent_two_of_minor01 ?_
  rw [grad_eval_lv3DH1, grad_eval_lv3DH2Poly]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hx0_pow : x 0 ^ (p * q₁ - 1) * x 0 = x 0 ^ (p * q₁) := pow_sub_one_mul hA (x 0)
  have hx1_pow : x 1 ^ (q * q₁ - 1) * x 1 = x 1 ^ (q * q₁) := pow_sub_one_mul hB (x 1)
  have hminor :
      1 * (x 0 ^ (p * q₁) * (((q * q₁ : ℕ) : ℝ) * x 1 ^ (q * q₁ - 1)) * x 2 ^ (p * p₁)) -
          c * (((p * q₁ : ℕ) : ℝ) * x 0 ^ (p * q₁ - 1) * x 1 ^ (q * q₁) * x 2 ^ (p * p₁)) =
        x 0 ^ (p * q₁ - 1) * x 1 ^ (q * q₁ - 1) * x 2 ^ (p * p₁) *
          (((q * q₁ : ℕ) : ℝ) * x 0 - c * ((p * q₁ : ℕ) : ℝ) * x 1) := by
    conv_lhs => rw [← hx0_pow, ← hx1_pow]
    ring
  rw [hminor]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hx0) (pow_ne_zero _ hx1))
    (pow_ne_zero _ hx2)) ?_
  intro heq; apply hxa; rw [hc] at heq; rw [ha, hc]
  push_cast at heq ⊢; field_simp at heq ⊢; linarith

private lemma lv3D_product_rpow_integrable
    {a c α β γ : ℝ} (ha : 0 < a) (hc : 0 < c) (hα : 1 ≤ α) (hβ1 : 1 ≤ β) (hγ1 : 1 ≤ γ)
    (hβ : β = α / a) (hγ : γ = α * c) {k : ℕ} (hk : 1 ≤ k)
    (hH_cont : ContDiff ℝ k
      (fun x : Fin 3 → ℝ ↦
        signedOrAbsRpow α (x 0) * signedOrAbsRpow β (x 1) * signedOrAbsRpow γ (x 2))) :
    let H : (Fin 3 → ℝ) → ℝ :=
      fun x ↦ signedOrAbsRpow α (x 0) * signedOrAbsRpow β (x 1) * signedOrAbsRpow γ (x 2)
    IsFirstIntegralOn k (lv3DField a c) H Set.univ ∧
      IsCompletelyIntegrableOn k (lv3DField a c) Set.univ := by
  intro H
  have hH_c1 : ContDiff ℝ 1 H := hH_cont.of_le (Nat.one_le_cast.mpr hk)
  have hd0 : ∀ x : Fin 3 → ℝ, DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ signedOrAbsRpow α (y 0)) x :=
    fun x ↦ ((contDiff_signedOrAbsRpow_of_le (by exact_mod_cast hα)).differentiable
      one_ne_zero).differentiableAt.comp x (by fun_prop)
  have hd1 : ∀ x : Fin 3 → ℝ, DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ signedOrAbsRpow β (y 1)) x :=
    fun x ↦ ((contDiff_signedOrAbsRpow_of_le (by exact_mod_cast hβ1)).differentiable
      one_ne_zero).differentiableAt.comp x (by fun_prop)
  have hd2 : ∀ x : Fin 3 → ℝ, DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ signedOrAbsRpow γ (y 2)) x :=
    fun x ↦ ((contDiff_signedOrAbsRpow_of_le (by exact_mod_cast hγ1)).differentiable
      one_ne_zero).differentiableAt.comp x (by fun_prop)
  have hd01 : ∀ x : Fin 3 → ℝ,
      DifferentiableAt ℝ
        (fun y : Fin 3 → ℝ ↦ signedOrAbsRpow α (y 0) * signedOrAbsRpow β (y 1)) x :=
    fun x ↦ (hd0 x).mul (hd1 x)
  have hgrad_off : ∀ x : Fin 3 → ℝ, x 0 ≠ 0 → x 1 ≠ 0 → x 2 ≠ 0 →
      grad H x =
        ![(α * signedOrAbsRpow α (x 0) / x 0) * signedOrAbsRpow β (x 1) * signedOrAbsRpow γ (x 2),
          signedOrAbsRpow α (x 0) * (β * signedOrAbsRpow β (x 1) / x 1) * signedOrAbsRpow γ (x 2),
          signedOrAbsRpow α (x 0) * signedOrAbsRpow β (x 1) *
            (γ * signedOrAbsRpow γ (x 2) / x 2)] := by
    intro x hx0 hx1 hx2
    refine grad_eq_of_partialDeriv3 ?_ ?_ ?_ <;>
      (change partialDeriv _ (fun y : Fin 3 → ℝ ↦
        (signedOrAbsRpow α (y 0) * signedOrAbsRpow β (y 1)) * signedOrAbsRpow γ (y 2)) x = _;
       rw [partialDeriv_mul _ (hd01 x) (hd2 x), partialDeriv_mul _ (hd0 x) (hd1 x),
        partialDeriv_signedOrAbsRpow_comp _ (by fun_prop) hx0,
        partialDeriv_signedOrAbsRpow_comp _ (by fun_prop) hx1,
        partialDeriv_signedOrAbsRpow_comp _ (by fun_prop) hx2,
        partialDeriv_coord3, partialDeriv_coord3, partialDeriv_coord3]; simp)
  let W : Set (Fin 3 → ℝ) :=
    (({x : Fin 3 → ℝ | x 0 ≠ 0} ∩ {x : Fin 3 → ℝ | x 1 ≠ 0}) ∩ {x : Fin 3 → ℝ | x 2 ≠ 0}) ∩
      {x : Fin 3 → ℝ | x 0 - (a * c) * x 1 ≠ 0}
  have hW : IsFullMeasureOpenOn W Set.univ :=
    isFullMeasureOpenOn_inter3
      (isFullMeasureOpenOn_inter3
        (isFullMeasureOpenOn_inter3 (isFullMeasureOpenOn_coord_ne_zero3 0)
          (isFullMeasureOpenOn_coord_ne_zero3 1)) (isFullMeasureOpenOn_coord_ne_zero3 2))
      (isFullMeasureOpenOn_sub_mul_ne_zero3 0 1 (by decide) (a * c))
  have ha0 : a ≠ 0 := ha.ne'; have hc0 : c ≠ 0 := hc.ne'
  have hα0 : α ≠ 0 := (lt_of_lt_of_le zero_lt_one hα).ne'
  have horth_W : ∀ x ∈ W, dotProduct (grad H x) (lv3DField a c x) = 0 := by
    rintro x ⟨⟨⟨(hx0 : x 0 ≠ 0), (hx1 : x 1 ≠ 0)⟩, (hx2 : x 2 ≠ 0)⟩, _⟩
    rw [hgrad_off x hx0 hx1 hx2, lv3DField_def]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [hβ, hγ]; field_simp; ring
  have horth : ∀ x ∈ (Set.univ : Set (Fin 3 → ℝ)), dotProduct (grad H x) (lv3DField a c x) = 0 :=
    fun x _ ↦ dotProduct_grad_eq_zero_of_dense hW (continuous_lv3DField a c) hH_c1 horth_W x
  have hli : ∀ x ∈ W,
      LinearIndependent ℝ
        (fun j : Fin 2 ↦ grad (![fun y ↦ MvPolynomial.eval y (lv3DH1 a c), H] j) x) := by
    rintro x ⟨⟨⟨(hx0 : x 0 ≠ 0), (hx1 : x 1 ≠ 0)⟩, (hx2 : x 2 ≠ 0)⟩,
      (hxa : x 0 - (a * c) * x 1 ≠ 0)⟩
    have hfun :
        (fun j : Fin 2 ↦ grad (![fun y ↦ MvPolynomial.eval y (lv3DH1 a c), H] j) x) =
          ![grad (fun y ↦ MvPolynomial.eval y (lv3DH1 a c)) x, grad H x] := by
      ext j k; fin_cases j <;> rfl
    rw [hfun]; refine linearIndependent_two_of_minor01 ?_
    rw [grad_eval_lv3DH1, hgrad_off x hx0 hx1 hx2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hs0 : signedOrAbsRpow α (x 0) ≠ 0 := signedOrAbsRpow_ne_zero hx0
    have hs1 : signedOrAbsRpow β (x 1) ≠ 0 := signedOrAbsRpow_ne_zero hx1
    have hs2 : signedOrAbsRpow γ (x 2) ≠ 0 := signedOrAbsRpow_ne_zero hx2
    have hminor :
        1 * (signedOrAbsRpow α (x 0) * (β * signedOrAbsRpow β (x 1) / x 1) *
              signedOrAbsRpow γ (x 2)) -
            c * ((α * signedOrAbsRpow α (x 0) / x 0) * signedOrAbsRpow β (x 1) *
              signedOrAbsRpow γ (x 2)) =
          (signedOrAbsRpow α (x 0) * signedOrAbsRpow β (x 1) * signedOrAbsRpow γ (x 2) * α /
            (a * x 0 * x 1)) * (x 0 - (a * c) * x 1) := by rw [hβ]; field_simp
    rw [hminor]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hs0 hs1) hs2) hα0)
      (mul_ne_zero (mul_ne_zero ha0 hx0) hx1)) hxa
  have hH1_fi : IsFirstIntegralOn k (lv3DField a c)
      (fun y ↦ MvPolynomial.eval y (lv3DH1 a c)) Set.univ :=
    (lv3DH1_isPolynomiallyFirstIntegralOn ha hc).isFirstIntegralOn (Nat.one_le_cast.mpr hk)
  have hci : IsCompletelyIntegrableOn k (lv3DField a c) Set.univ :=
    isCompletelyIntegrableOn_fin_three_of_li (Nat.one_le_cast.mpr hk)
      hH1_fi.contDiffOn hH_cont.contDiffOn isOpen_univ hW hli
      (Fin.forall_fin_two.mpr ⟨fun x _ ↦ (isFirstIntegralOn_pi_iff.mp hH1_fi).2.2.2 x (mem_univ x),
        horth⟩)
  have hind : IsFunctionallyIndependentOn ![fun y ↦ MvPolynomial.eval y (lv3DH1 a c), H] Set.univ :=
    isFunctionallyIndependentOn_pi_iff.mpr ⟨W, hW, hli⟩
  exact ⟨isFirstIntegralOn_pi_iff.mpr
    ⟨Nat.one_le_cast.mpr hk, hH_cont.contDiffOn, hind.isLocallyNonconstantOn isOpen_univ 1, horth⟩,
    hci⟩

/-- Second `C^k` first integral `H₂(x, y, z) = x^a y z^{a c}` for `1 < c` and `1 < a`. -/
@[expose, nolint defsWithUnderscore] noncomputable def lv3DH2GtGt (a c : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  signedOrAbsRpow a (x 0) * x 1 * signedOrAbsRpow (a * c) (x 2)

/-- Definitional equality for `lv3DH2GtGt`. -/
theorem lv3DH2_gt_gt_def (a c : ℝ) (x : Fin 3 → ℝ) :
    lv3DH2GtGt a c x = signedOrAbsRpow a (x 0) * x 1 * signedOrAbsRpow (a * c) (x 2) := rfl

/-- Evaluation of `lv3DH2GtGt`. -/
@[simp, grind =]
theorem lv3DH2_gt_gt_apply (a c : ℝ) (x : Fin 3 → ℝ) :
    lv3DH2GtGt a c x = signedOrAbsRpow a (x 0) * x 1 * signedOrAbsRpow (a * c) (x 2) := rfl

private lemma lv3DH2_gt_gt_int_and_ci {a c : ℝ} (hc : 1 < c) (ha : 1 < a)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ min (Nat.floor a) (Nat.floor (a * c))) :
    IsFirstIntegralOn k (lv3DField a c) (lv3DH2GtGt a c) Set.univ ∧
      IsCompletelyIntegrableOn k (lv3DField a c) Set.univ := by
  have ha0 : 0 < a := zero_lt_one.trans ha; have hc0 : 0 < c := zero_lt_one.trans hc
  have hkα : (k : ℝ) ≤ a := le_trans (Nat.cast_le.mpr (le_trans hk (min_le_left _ _)))
    (Nat.floor_le ha0.le)
  have hkγ : (k : ℝ) ≤ a * c := le_trans (Nat.cast_le.mpr (le_trans hk (min_le_right _ _)))
    (Nat.floor_le (mul_pos ha0 hc0).le)
  have hfun : lv3DH2GtGt a c =
      fun x ↦ signedOrAbsRpow a (x 0) * signedOrAbsRpow 1 (x 1) * signedOrAbsRpow (a * c) (x 2) :=
    funext fun x ↦ by simp [signedOrAbsRpow_one]
  rw [hfun]
  exact lv3D_product_rpow_integrable ha0 hc0 ha.le le_rfl (one_lt_mul ha.le hc).le
    (by rw [div_self ha0.ne']) rfl hk1
    (contDiff_three_var_rpow (contDiff_signedOrAbsRpow_of_le hkα)
      (contDiff_signedOrAbsRpow_one_nat k) (contDiff_signedOrAbsRpow_of_le hkγ))

/-- For `1 < c`, `1 < a`, and `1 ≤ k ≤ min ⌊a⌋ ⌊a c⌋`, `lv3DH2GtGt a c` is a `C^k` first
integral of `lv3DField a c` on `Set.univ`. -/
theorem lv3DH2_gt_gt_isFirstIntegralOn {a c : ℝ} (hc : 1 < c) (ha : 1 < a)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ min (Nat.floor a) (Nat.floor (a * c))) :
    IsFirstIntegralOn k (lv3DField a c) (lv3DH2GtGt a c) Set.univ :=
  (lv3DH2_gt_gt_int_and_ci hc ha hk1 hk).1

/-- For `1 < c`, `1 < a`, and `1 ≤ k ≤ min ⌊a⌋ ⌊a c⌋`, `lv3DField a c` is `C^k` completely
integrable on `Set.univ`. -/
theorem lv3DField_isCompletelyIntegrableOn_gt_gt {a c : ℝ} (hc : 1 < c) (ha : 1 < a)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ min (Nat.floor a) (Nat.floor (a * c))) :
    IsCompletelyIntegrableOn k (lv3DField a c) Set.univ :=
  (lv3DH2_gt_gt_int_and_ci hc ha hk1 hk).2

/-- Second `C^k` first integral `H₂(x, y, z) = x y^{1 / a} z^c` for `1 < c` and `0 < a < 1`. -/
@[expose, nolint defsWithUnderscore] noncomputable def lv3DH2GtLt (a c : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  x 0 * signedOrAbsRpow (1 / a) (x 1) * signedOrAbsRpow c (x 2)

/-- Definitional equality for `lv3DH2GtLt`. -/
theorem lv3DH2_gt_lt_def (a c : ℝ) (x : Fin 3 → ℝ) :
    lv3DH2GtLt a c x = x 0 * signedOrAbsRpow (1 / a) (x 1) * signedOrAbsRpow c (x 2) := rfl

/-- Evaluation of `lv3DH2GtLt`. -/
@[simp, grind =]
theorem lv3DH2_gt_lt_apply (a c : ℝ) (x : Fin 3 → ℝ) :
    lv3DH2GtLt a c x = x 0 * signedOrAbsRpow (1 / a) (x 1) * signedOrAbsRpow c (x 2) := rfl

private lemma lv3DH2_gt_lt_int_and_ci {a c : ℝ} (hc : 1 < c) (ha0 : 0 < a) (ha1 : a < 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ min (Nat.floor (1 / a)) (Nat.floor c)) :
    IsFirstIntegralOn k (lv3DField a c) (lv3DH2GtLt a c) Set.univ ∧
      IsCompletelyIntegrableOn k (lv3DField a c) Set.univ := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hkβ : (k : ℝ) ≤ 1 / a := le_trans (Nat.cast_le.mpr (le_trans hk (min_le_left _ _)))
    (Nat.floor_le (by positivity))
  have hkγ : (k : ℝ) ≤ c := le_trans (Nat.cast_le.mpr (le_trans hk (min_le_right _ _)))
    (Nat.floor_le hc0.le)
  have hfun : lv3DH2GtLt a c =
      fun x ↦ signedOrAbsRpow 1 (x 0) * signedOrAbsRpow (1 / a) (x 1) * signedOrAbsRpow c (x 2) :=
    funext fun x ↦ by simp [signedOrAbsRpow_one]
  rw [hfun]
  exact lv3D_product_rpow_integrable ha0 hc0 le_rfl (one_le_one_div ha0 ha1.le) hc.le
    rfl (one_mul c).symm hk1
    (contDiff_three_var_rpow (contDiff_signedOrAbsRpow_one_nat k)
      (contDiff_signedOrAbsRpow_of_le hkβ) (contDiff_signedOrAbsRpow_of_le hkγ))

/-- For `1 < c`, `0 < a < 1`, and `1 ≤ k ≤ min ⌊1 / a⌋ ⌊c⌋`, `lv3DH2GtLt a c` is a `C^k` first
integral of `lv3DField a c` on `Set.univ`. -/
theorem lv3DH2_gt_lt_isFirstIntegralOn {a c : ℝ} (hc : 1 < c) (ha0 : 0 < a) (ha1 : a < 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ min (Nat.floor (1 / a)) (Nat.floor c)) :
    IsFirstIntegralOn k (lv3DField a c) (lv3DH2GtLt a c) Set.univ :=
  (lv3DH2_gt_lt_int_and_ci hc ha0 ha1 hk1 hk).1

/-- For `1 < c`, `0 < a < 1`, and `1 ≤ k ≤ min ⌊1 / a⌋ ⌊c⌋`, `lv3DField a c` is `C^k` completely
integrable on `Set.univ`. -/
theorem lv3DField_isCompletelyIntegrableOn_gt_lt {a c : ℝ} (hc : 1 < c) (ha0 : 0 < a) (ha1 : a < 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ min (Nat.floor (1 / a)) (Nat.floor c)) :
    IsCompletelyIntegrableOn k (lv3DField a c) Set.univ :=
  (lv3DH2_gt_lt_int_and_ci hc ha0 ha1 hk1 hk).2

/-- Second `C^k` first integral `H₂(x, y, z) = x^{a / c} y^{1 / c} z^a` for `0 < c < 1` and
`1 < a`. -/
@[expose, nolint defsWithUnderscore] noncomputable def lv3DH2LtGt (a c : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  signedOrAbsRpow (a / c) (x 0) * signedOrAbsRpow (1 / c) (x 1) * signedOrAbsRpow a (x 2)

/-- Definitional equality for `lv3DH2LtGt`. -/
theorem lv3DH2_lt_gt_def (a c : ℝ) (x : Fin 3 → ℝ) :
    lv3DH2LtGt a c x =
      signedOrAbsRpow (a / c) (x 0) * signedOrAbsRpow (1 / c) (x 1) * signedOrAbsRpow a (x 2) :=
  rfl

/-- Evaluation of `lv3DH2LtGt`. -/
@[simp, grind =]
theorem lv3DH2_lt_gt_apply (a c : ℝ) (x : Fin 3 → ℝ) :
    lv3DH2LtGt a c x =
      signedOrAbsRpow (a / c) (x 0) * signedOrAbsRpow (1 / c) (x 1) * signedOrAbsRpow a (x 2) :=
  rfl

private lemma lv3DH2_lt_gt_int_and_ci {a c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (ha : 1 < a)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ min (Nat.floor (1 / c)) (Nat.floor a)) :
    IsFirstIntegralOn k (lv3DField a c) (lv3DH2LtGt a c) Set.univ ∧
      IsCompletelyIntegrableOn k (lv3DField a c) Set.univ := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hkβ : (k : ℝ) ≤ 1 / c := le_trans (Nat.cast_le.mpr (le_trans hk (min_le_left _ _)))
    (Nat.floor_le (by positivity))
  have hkγ : (k : ℝ) ≤ a := le_trans (Nat.cast_le.mpr (le_trans hk (min_le_right _ _)))
    (Nat.floor_le ha0.le)
  have hac_ge : a ≤ a / c := (le_div_iff₀ hc0).mpr (mul_le_of_le_one_right ha0.le hc1.le)
  exact lv3D_product_rpow_integrable ha0 hc0 (le_trans ha.le hac_ge)
    (one_le_one_div hc0 hc1.le) ha.le (by field_simp) (div_mul_cancel₀ a hc0.ne').symm hk1
    (contDiff_three_var_rpow (contDiff_signedOrAbsRpow_of_le (le_trans hkγ hac_ge))
      (contDiff_signedOrAbsRpow_of_le hkβ) (contDiff_signedOrAbsRpow_of_le hkγ))

/-- For `0 < c < 1`, `1 < a`, and `1 ≤ k ≤ min ⌊1 / c⌋ ⌊a⌋`, `lv3DH2LtGt a c` is a `C^k` first
integral of `lv3DField a c` on `Set.univ`. -/
theorem lv3DH2_lt_gt_isFirstIntegralOn {a c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (ha : 1 < a)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ min (Nat.floor (1 / c)) (Nat.floor a)) :
    IsFirstIntegralOn k (lv3DField a c) (lv3DH2LtGt a c) Set.univ :=
  (lv3DH2_lt_gt_int_and_ci hc0 hc1 ha hk1 hk).1

/-- For `0 < c < 1`, `1 < a`, and `1 ≤ k ≤ min ⌊1 / c⌋ ⌊a⌋`, `lv3DField a c` is `C^k` completely
integrable on `Set.univ`. -/
theorem lv3DField_isCompletelyIntegrableOn_lt_gt {a c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (ha : 1 < a)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ min (Nat.floor (1 / c)) (Nat.floor a)) :
    IsCompletelyIntegrableOn k (lv3DField a c) Set.univ :=
  (lv3DH2_lt_gt_int_and_ci hc0 hc1 ha hk1 hk).2

/-- Second `C^k` first integral `H₂(x, y, z) = x^{1 / c} y^{1 / (a c)} z` for `0 < c < 1` and
`0 < a < 1`. -/
@[expose, nolint defsWithUnderscore] noncomputable def lv3DH2LtLt (a c : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  signedOrAbsRpow (1 / c) (x 0) * signedOrAbsRpow (1 / (a * c)) (x 1) * x 2

/-- Definitional equality for `lv3DH2LtLt`. -/
theorem lv3DH2_lt_lt_def (a c : ℝ) (x : Fin 3 → ℝ) :
    lv3DH2LtLt a c x =
      signedOrAbsRpow (1 / c) (x 0) * signedOrAbsRpow (1 / (a * c)) (x 1) * x 2 := rfl

/-- Evaluation of `lv3DH2LtLt`. -/
@[simp, grind =]
theorem lv3DH2_lt_lt_apply (a c : ℝ) (x : Fin 3 → ℝ) :
    lv3DH2LtLt a c x =
      signedOrAbsRpow (1 / c) (x 0) * signedOrAbsRpow (1 / (a * c)) (x 1) * x 2 := rfl

private lemma lv3DH2_lt_lt_int_and_ci {a c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (ha0 : 0 < a) (ha1 : a < 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ min (Nat.floor (1 / c)) (Nat.floor (1 / (a * c)))) :
    IsFirstIntegralOn k (lv3DField a c) (lv3DH2LtLt a c) Set.univ ∧
      IsCompletelyIntegrableOn k (lv3DField a c) Set.univ := by
  have hac0 : 0 < a * c := mul_pos ha0 hc0
  have hac1 : a * c < 1 := by
    calc a * c < 1 * c := mul_lt_mul_of_pos_right ha1 hc0
      _ = c := one_mul c
      _ < 1 := hc1
  have hkα : (k : ℝ) ≤ 1 / c := le_trans (Nat.cast_le.mpr (le_trans hk (min_le_left _ _)))
    (Nat.floor_le (by positivity))
  have hkβ : (k : ℝ) ≤ 1 / (a * c) := le_trans (Nat.cast_le.mpr (le_trans hk (min_le_right _ _)))
    (Nat.floor_le (by positivity))
  have hfun : lv3DH2LtLt a c =
      fun x ↦ signedOrAbsRpow (1 / c) (x 0) * signedOrAbsRpow (1 / (a * c)) (x 1) *
        signedOrAbsRpow 1 (x 2) :=
    funext fun x ↦ by simp [signedOrAbsRpow_one]
  rw [hfun]
  exact lv3D_product_rpow_integrable ha0 hc0 (one_le_one_div hc0 hc1.le)
    (one_le_one_div hac0 hac1.le) le_rfl (by field_simp) (one_div_mul_cancel hc0.ne').symm hk1
    (contDiff_three_var_rpow (contDiff_signedOrAbsRpow_of_le hkα)
      (contDiff_signedOrAbsRpow_of_le hkβ) (contDiff_signedOrAbsRpow_one_nat k))

/-- For `0 < c < 1`, `0 < a < 1`, and `1 ≤ k ≤ min ⌊1 / c⌋ ⌊1 / (a c)⌋`, `lv3DH2LtLt a c` is a
`C^k` first integral of `lv3DField a c` on `Set.univ`. -/
theorem lv3DH2_lt_lt_isFirstIntegralOn {a c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (ha0 : 0 < a) (ha1 : a < 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ min (Nat.floor (1 / c)) (Nat.floor (1 / (a * c)))) :
    IsFirstIntegralOn k (lv3DField a c) (lv3DH2LtLt a c) Set.univ :=
  (lv3DH2_lt_lt_int_and_ci hc0 hc1 ha0 ha1 hk1 hk).1

/-- For `0 < c < 1`, `0 < a < 1`, and `1 ≤ k ≤ min ⌊1 / c⌋ ⌊1 / (a c)⌋`, `lv3DField a c` is `C^k`
completely integrable on `Set.univ`. -/
theorem lv3DField_isCompletelyIntegrableOn_lt_lt {a c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (ha0 : 0 < a) (ha1 : a < 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ min (Nat.floor (1 / c)) (Nat.floor (1 / (a * c)))) :
    IsCompletelyIntegrableOn k (lv3DField a c) Set.univ :=
  (lv3DH2_lt_lt_int_and_ci hc0 hc1 ha0 ha1 hk1 hk).2

end GlobalIntegrability

/-! ### Source erratum counterexample (lines 1141 and 1151) -/

section Erratum

private lemma three_halves_not_int : ¬ ∃ m : ℤ, (m : ℝ) = (3 / 2 : ℝ) := by
  rintro ⟨m, hm⟩
  have hm2 : 2 * m = 3 := by exact_mod_cast (show (2 : ℝ) * (m : ℝ) = 3 by linarith)
  omega

private lemma deriv_abs_rpow_three_halves_zero :
    deriv (fun t : ℝ ↦ |t| ^ (3 / 2 : ℝ)) 0 = 0 := by
  have hd : HasDerivAt (fun t : ℝ ↦ |t| ^ (3 / 2 : ℝ)) 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hnorm : Tendsto (fun t : ℝ ↦ ‖slope (fun s : ℝ ↦ |s| ^ (3 / 2 : ℝ)) 0 t‖)
        (𝓝[≠] 0) (𝓝 0) := by
      have hev : (fun t : ℝ ↦ ‖slope (fun s : ℝ ↦ |s| ^ (3 / 2 : ℝ)) 0 t‖) =ᶠ[𝓝[≠] 0]
          fun t : ℝ ↦ |t| ^ (1 / 2 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
        rw [slope_def_field, abs_zero, Real.zero_rpow (by norm_num), sub_zero, sub_zero,
          Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
        have h32 : |t| ^ (3 / 2 : ℝ) = |t| * |t| ^ (1 / 2 : ℝ) := by
          conv_lhs => rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
          rw [Real.rpow_add (abs_pos.mpr ht0), Real.rpow_one]
        rw [h32, mul_div_cancel_left₀ _ (abs_ne_zero.mpr ht0)]
      rw [tendsto_congr' hev]
      have hcont : Continuous (fun t : ℝ ↦ |t| ^ (1 / 2 : ℝ)) :=
        (continuous_abs : Continuous (abs : ℝ → ℝ)).rpow_const fun _ ↦ Or.inr (by norm_num)
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  exact hd.deriv

/-- For `1 < c`, the integrating factor `lv3DR1 c` diverges to `+∞` as `z → 0⁺`, so it has no
continuous (hence no `C^1`) extension across `{x | x 2 = 0}`. -/
theorem tendsto_lv3DR1_atTop_of_one_lt {c : ℝ} (hc : 1 < c) :
    Tendsto (fun t : ℝ ↦ lv3DR1 c ![0, 0, t]) (𝓝[>] 0) atTop := by
  have heq : (fun t : ℝ ↦ lv3DR1 c ![0, 0, t]) =ᶠ[𝓝[>] 0]
      fun t : ℝ ↦ (1 / c) * (t ^ (c - 1))⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [lv3DR1_apply, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      signedOrAbsRpow_eq_rpow_of_pos ht, ← Real.rpow_neg ht.le, neg_sub]
  rw [tendsto_congr' heq]
  have h0 : Tendsto (fun t : ℝ ↦ t ^ (c - 1)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (c - 1)) 0 :=
        ((continuous_id : Continuous (id : ℝ → ℝ)).rpow_const
          fun _ ↦ Or.inr (sub_pos.mpr hc).le).continuousAt
      simpa [Real.zero_rpow (sub_pos.mpr hc).ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact Real.rpow_pos_of_pos ht _
  exact h0.inv_tendsto_nhdsGT_zero.const_mul_atTop (div_pos one_pos (zero_lt_one.trans hc))

/-- For `0 < c < 1`, the integrating factor `lv3DR2 c` diverges to `+∞` as `x → 0⁺`, so it has no
continuous (hence no `C^1`) extension across `{x | x 0 = 0}`. -/
theorem tendsto_lv3DR2_atTop_of_lt_one {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Tendsto (fun t : ℝ ↦ lv3DR2 c ![t, 0, 0]) (𝓝[>] 0) atTop := by
  have heq : (fun t : ℝ ↦ lv3DR2 c ![t, 0, 0]) =ᶠ[𝓝[>] 0]
      fun t : ℝ ↦ (t ^ (1 / c - 1))⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [lv3DR2_apply, Matrix.cons_val_zero, signedOrAbsRpow_eq_rpow_of_pos ht,
      ← Real.rpow_neg ht.le, neg_sub]
  rw [tendsto_congr' heq]
  have hsub : 0 < 1 / c - 1 := sub_pos.mpr ((one_lt_div hc0).mpr hc1)
  have h0 : Tendsto (fun t : ℝ ↦ t ^ (1 / c - 1)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (1 / c - 1)) 0 :=
        ((continuous_id : Continuous (id : ℝ → ℝ)).rpow_const
          fun _ ↦ Or.inr hsub.le).continuousAt
      have htend : Tendsto (fun t : ℝ ↦ t ^ (1 / c - 1)) (𝓝[>] 0)
          (𝓝 ((0 : ℝ) ^ (1 / c - 1))) := hcont.tendsto.mono_left nhdsWithin_le_nhds
      rwa [Real.zero_rpow hsub.ne'] at htend
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact Real.rpow_pos_of_pos ht _
  exact h0.inv_tendsto_nhdsGT_zero

/-- Counterexample witnessing the reversed inequality on lines 1141 and 1151 of
`arXiv:2501.17946v1`: for `a = 3 / 2` and irrational `c = √2 ∉ ℚ⁺` (so `1 < c`, `1 < a`, and
`min ⌊a⌋ ⌊a * c⌋ = 1`), `k = 2 ≥ 1` fails `ContDiff ℝ 2 (lv3DH2GtGt (3 / 2) (Real.sqrt 2))`
because `t ↦ |t| ^ (3 / 2)` is not twice differentiable at `0`. -/
theorem lv3DH2_gt_gt_not_contDiff_two_erratum :
    Irrational (Real.sqrt 2) ∧ (1 : ℝ) < Real.sqrt 2 ∧ (1 : ℝ) < 3 / 2 ∧
      min (Nat.floor (3 / 2 : ℝ)) (Nat.floor ((3 / 2 : ℝ) * Real.sqrt 2)) = 1 ∧
      ¬ ContDiff ℝ 2 (lv3DH2GtGt (3 / 2) (Real.sqrt 2)) := by
  have h1_lt : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  refine ⟨irrational_sqrt_two, h1_lt, by norm_num, ?_, ?_⟩
  · have hfloor_a : Nat.floor (3 / 2 : ℝ) = 1 := by
      rw [Nat.floor_eq_iff (by norm_num)]; norm_num
    have hfloor_ac : 1 ≤ Nat.floor ((3 / 2 : ℝ) * Real.sqrt 2) :=
      Nat.le_floor (by norm_num; nlinarith)
    rw [hfloor_a, Nat.min_eq_left hfloor_ac]
  intro hcd
  let slice : ℝ → Fin 3 → ℝ := fun t ↦ ![t, 1, 1]
  have hslice_cd : ContDiff ℝ 2 slice := by
    rw [contDiff_pi]; intro i; fin_cases i <;> dsimp [slice] <;> fun_prop
  have hcomp_eq : lv3DH2GtGt (3 / 2) (Real.sqrt 2) ∘ slice =
      fun t : ℝ ↦ |t| ^ (3 / 2 : ℝ) := by
    ext t
    simp only [Function.comp_apply, lv3DH2_gt_gt_apply, slice, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one]
    have h3 : signedOrAbsRpow ((3 / 2 : ℝ) * Real.sqrt 2) 1 = 1 := by
      rw [signedOrAbsRpow_eq_rpow_of_pos one_pos, Real.one_rpow]
    rw [h3, mul_one, signedOrAbsRpow_of_not_int three_halves_not_int]
  have hf_cd : ContDiff ℝ 2 (fun t : ℝ ↦ |t| ^ (3 / 2 : ℝ)) := by
    rw [← hcomp_eq]; exact hcd.comp hslice_cd
  have h2 : (2 : ℕ∞ω) = ((1 + 1 : ℕ) : ℕ∞ω) := by norm_num
  rw [h2, Nat.cast_add_one, contDiff_succ_iff_deriv] at hf_cd
  have hderiv_diff : DifferentiableAt ℝ (deriv (fun t : ℝ ↦ |t| ^ (3 / 2 : ℝ))) 0 :=
    (hf_cd.2.2.differentiable one_ne_zero) 0
  have hd_tendsto :
      Tendsto (fun t : ℝ ↦ slope (deriv (fun s : ℝ ↦ |s| ^ (3 / 2 : ℝ))) 0 t)
        (𝓝[≠] 0) (𝓝 (deriv (deriv (fun s : ℝ ↦ |s| ^ (3 / 2 : ℝ))) 0)) :=
    hasDerivAt_iff_tendsto_slope.mp hderiv_diff.hasDerivAt
  let d := deriv (deriv (fun s : ℝ ↦ |s| ^ (3 / 2 : ℝ))) 0
  have hbound :
      ∀ᶠ t : ℝ in 𝓝[≠] 0, |slope (deriv (fun s : ℝ ↦ |s| ^ (3 / 2 : ℝ))) 0 t| < |d| + 1 := by
    have hmem : Metric.ball d 1 ∈ 𝓝 d := Metric.ball_mem_nhds d zero_lt_one
    refine (hd_tendsto.eventually hmem).mono fun t (ht : dist _ d < 1) ↦ ?_
    rw [Real.dist_eq] at ht
    have htri : |slope (deriv (fun s : ℝ ↦ |s| ^ (3 / 2 : ℝ))) 0 t| ≤
        |slope (deriv (fun s : ℝ ↦ |s| ^ (3 / 2 : ℝ))) 0 t - d| + |d| := by
      simpa using abs_add_le (slope (deriv (fun s : ℝ ↦ |s| ^ (3 / 2 : ℝ))) 0 t - d) d
    linarith
  rw [nhdsWithin, eventually_inf_principal] at hbound
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hbound
  let N : ℝ := max (|d| + 2) (2 / δ + 1)
  have hN_ge1 : 1 ≤ N := le_trans (by linarith [abs_nonneg d]) (le_max_left _ _)
  have hN_pos : 0 < N := zero_lt_one.trans_le hN_ge1
  let t₀ : ℝ := (1 / N) ^ 2
  have ht₀_pos : 0 < t₀ := sq_pos_of_pos (div_pos one_pos hN_pos)
  have ht₀_lt_δ : dist t₀ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
    have hN_gt : 2 / δ < N := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have h2 : 2 < δ * N := by linarith [(div_lt_iff₀ hδ).mp hN_gt]
    have h1N : 1 / N < δ / 2 := (div_lt_iff₀ hN_pos).mpr (by linarith)
    have h1N_pos : 0 < 1 / N := div_pos one_pos hN_pos
    have h1N_le1 : 1 / N ≤ 1 := (div_le_one hN_pos).mpr hN_ge1
    have hsq : t₀ ≤ 1 / N := by dsimp [t₀]; nlinarith
    linarith
  have hslope_lt : |slope (deriv (fun s : ℝ ↦ |s| ^ (3 / 2 : ℝ))) 0 t₀| < |d| + 1 :=
    hball ht₀_lt_δ ht₀_pos.ne'
  have hderiv_t₀ : deriv (fun s : ℝ ↦ |s| ^ (3 / 2 : ℝ)) t₀ = (3 / 2 : ℝ) * (1 / N) := by
    rw [(hasDerivAt_abs_rpow_of_ne ht₀_pos.ne').deriv, abs_of_pos ht₀_pos]
    have ht₀_half : t₀ ^ (1 / 2 : ℝ) = 1 / N := by
      dsimp [t₀]
      rw [← Real.rpow_natCast (1 / N) 2, ← Real.rpow_mul (div_nonneg zero_le_one hN_pos.le)]
      norm_num
    have h32 : t₀ ^ (3 / 2 : ℝ) = t₀ * t₀ ^ (1 / 2 : ℝ) := by
      conv_lhs => rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
      rw [Real.rpow_add ht₀_pos, Real.rpow_one]
    rw [h32, mul_div_assoc, mul_div_cancel_left₀ _ ht₀_pos.ne', ht₀_half]
  have hslope_eq : slope (deriv (fun s : ℝ ↦ |s| ^ (3 / 2 : ℝ))) 0 t₀ = (3 / 2 : ℝ) * N := by
    rw [slope_def_field, deriv_abs_rpow_three_halves_zero, sub_zero, sub_zero, hderiv_t₀]
    dsimp [t₀]; field_simp
  rw [hslope_eq, abs_of_pos (mul_pos (by norm_num) hN_pos)] at hslope_lt
  have hN_ge : |d| + 2 ≤ N := le_max_left _ _
  linarith [abs_nonneg d]

end Erratum

end Papers.arxiv_2501_17946
