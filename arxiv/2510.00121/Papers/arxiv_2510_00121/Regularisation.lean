module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curt Healey, "On a comprehensive review of
   a proof of Löwner's theorem", arXiv:2510.00121, https://arxiv.org/abs/2510.00121v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Curt Healey,
"On a comprehensive review of a proof of Löwner's theorem",
arXiv:2510.00121 (v2), https://arxiv.org/abs/2510.00121v2.
Original paper copyright (c) 2025 Curt Healey, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_2510_00121.Defs
public import Papers.arxiv_2510_00121.Mollifier

import Papers.arxiv_2510_00121.DividedDifferences
import Papers.arxiv_2510_00121.LoewnerMatrix
import Papers.arxiv_2510_00121.OperatorMonotone

/-!
# Operator Monotonicity of Divided Differences and Smooth Regularisation

Concluding `C⋆`-algebra theorem of Section 3.2 ("The Chain Rule and Divided Differences") together
with the main regularisation theorems of Section 4.2 ("Regularisation") of Curt Healey's review of
Löwner's theorem (`arXiv:2510.00121v2`), establishing:

* `C⋆`-algebra operator monotonicity of `L_{t₁} f` for twice continuously differentiable operator
  convex functions `f`, and its operator-concave dual for `-L_{t₁} f`.
* Shift invariance and preservation of operator monotonicity and operator concavity under smooth
  interval regularisation `intervalRegularisation` and shifted half-line mollification
  `halfLineSmoothApprox`.
* Differentiability (`C¹` regularity) of arbitrary operator monotone functions on `(0, ∞)` and
  operator monotonicity of `-L_{t₁} f` on `(0, ∞)` for every `t₁ > 0`, proved without assuming
  smoothness a priori via mollification and compact diagonal subsequence extraction.
* Pointwise value and derivative approximation of positive operator monotone functions on `(0, ∞)`
  and on bounded open subintervals `(a, b) ⊆ (0, ∞)` by `C^∞` operator monotone functions.

## Main declarations

* `OperatorMonotone.loewnerTransform_neg`,
  `OperatorMonotone.isOperatorMonotoneOn_loewnerTransform_of_isOperatorConvexOn`,
  `OperatorMonotone.isOperatorMonotoneOn_Ioo_loewnerTransform_of_isOperatorConvexOn`,
  `OperatorMonotone.isOperatorMonotoneOn_neg_loewnerTransform_of_isOperatorConcaveOn`,
  `OperatorMonotone.isOperatorMonotoneOn_Ioo_neg_loewnerTransform_of_isOperatorConcaveOn`:
  operator monotonicity of `L_{t₁} f` (resp. `-L_{t₁} f`) for `C²` operator convex (resp. concave)
  functions.
* `OperatorMonotone.IsOperatorMonotoneOrderOn.mono`, `OperatorMonotone.IsOperatorMonotoneOn.mono`,
  `OperatorMonotone.IsOperatorMonotoneOrderOn.comp_add_right`,
  `OperatorMonotone.IsOperatorMonotoneOrderOn.add_right_Ioi`,
  `OperatorMonotone.IsOperatorMonotoneOn.comp_add_right`,
  `OperatorMonotone.IsOperatorMonotoneOn.add_right_Ioi`: domain restriction and real-shift
  invariance of operator monotonicity.
* `OperatorMonotone.isOperatorMonotoneOn_halfLineSmoothApprox`,
  `OperatorMonotone.isOperatorConcaveOn_halfLineSmoothApprox`,
  `OperatorMonotone.isOperatorMonotoneOn_intervalRegularisation`,
  `OperatorMonotone.isOperatorConcaveOn_intervalRegularisation`: preservation of operator
  monotonicity and concavity under smooth mollification.
* `differentiableOn_and_isOperatorMonotoneOn_neg_loewnerTransform_of_isOperatorMonotoneOn`,
  `OperatorMonotone.IsOperatorMonotoneOn.differentiableOn_Ioi`,
  `OperatorMonotone.IsOperatorMonotoneOn.contDiffOn_one_Ioi`,
  `OperatorMonotone.IsOperatorMonotoneOn.isOperatorMonotoneOn_neg_loewnerTransform_Ioi`,
  `OperatorMonotone.differentiableOn_and_isOperatorMonotoneOn_neg_loewnerTransform_of_mapsTo_Ioi`:
  differentiability, `C¹` regularity, and operator monotonicity of `-L_{t₁} f` on `(0, ∞)`.
* `OperatorMonotone.tendsto_and_tendsto_deriv_halfLineSmoothApprox_of_isOperatorMonotoneOn`,
  `OperatorMonotone.exists_contDiffOn_top_isOperatorMonotoneOn_Ioi_tendsto`,
  `OperatorMonotone.exists_contDiffOn_top_isOperatorMonotoneOn_tendsto`: smooth `C^∞` operator
  monotone approximations converging pointwise in value and first derivative.

## Source correspondence

Read against Section 3.2 (lines 794–800) and Section 4.2 (lines 860–885) of
`loewner_theorem_review.tex` (`arXiv:2510.00121v2`):
* `\label{concavity-implies-divided-difference-is-operator-monotone}` (lines 795–800):
  `OperatorMonotone.isOperatorMonotoneOn_loewnerTransform_of_isOperatorConvexOn`,
  `OperatorMonotone.isOperatorMonotoneOn_Ioo_loewnerTransform_of_isOperatorConvexOn`,
  `OperatorMonotone.isOperatorMonotoneOn_neg_loewnerTransform_of_isOperatorConcaveOn`,
  `OperatorMonotone.isOperatorMonotoneOn_Ioo_neg_loewnerTransform_of_isOperatorConcaveOn`.
* `\label{divided-difference-is-operator-monotone-decreasing}` (lines 862–875):
  `OperatorMonotone.isOperatorMonotoneOn_halfLineSmoothApprox`,
  `OperatorMonotone.isOperatorConcaveOn_halfLineSmoothApprox`,
  `OperatorMonotone.isOperatorMonotoneOn_intervalRegularisation`,
  `OperatorMonotone.isOperatorConcaveOn_intervalRegularisation`,
  `differentiableOn_and_isOperatorMonotoneOn_neg_loewnerTransform_of_isOperatorMonotoneOn`,
  `OperatorMonotone.differentiableOn_and_isOperatorMonotoneOn_neg_loewnerTransform_of_mapsTo_Ioi`.
* `\label{regularisation-gives-infinitely-differentiable-functions-converging-pointwise}`
  (lines 879–884):
  `OperatorMonotone.exists_contDiffOn_top_isOperatorMonotoneOn_tendsto`,
  `OperatorMonotone.exists_contDiffOn_top_isOperatorMonotoneOn_Ioi_tendsto`,
  `OperatorMonotone.tendsto_and_tendsto_deriv_halfLineSmoothApprox_of_isOperatorMonotoneOn`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_00121

namespace OperatorMonotone

open Filter Matrix MeasureTheory Set
open scoped ContDiff Interval MatrixOrder Matrix.Norms.L2Operator Topology ComplexOrder

universe u

/-! ### Operator Monotonicity of `L_{t₁} f` for `C²` Operator Convex and Concave Functions -/

section ConvexLoewnerTransform

/-- Negation commutes with `OperatorMonotone.loewnerTransform`: `L_{t₁}(-f) = -L_{t₁} f`. -/
theorem loewnerTransform_neg (f : ℝ → ℝ) (t₁ : ℝ) :
    loewnerTransform (-f) t₁ = -loewnerTransform f t₁ := by
  ext t
  by_cases h : t = t₁
  · subst h
    simp [loewnerTransform_self, deriv.neg]
  · rw [Pi.neg_apply, loewnerTransform_of_ne (-f) h, loewnerTransform_of_ne f h,
      Pi.neg_apply, Pi.neg_apply]
    ring

/-- **Operator monotonicity of `L_{t₁} f` from operator convexity (open convex domain).**
If `f : ℝ → ℝ` is twice continuously differentiable and operator convex on an open convex set
`U ⊆ ℝ`, then `loewnerTransform f t₁` is operator monotone on `U` for every `t₁ ∈ U`. -/
theorem isOperatorMonotoneOn_loewnerTransform_of_isOperatorConvexOn
    {U : Set ℝ} (hUo : IsOpen U) (hUc : Convex ℝ U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f U) (hconv : IsOperatorConvexOn.{u} U f)
    {t₁ : ℝ} (ht₁ : t₁ ∈ U) :
    IsOperatorMonotoneOn.{u} U (loewnerTransform f t₁) :=
  (isOperatorMonotoneOn_iff_forall_order_of_isOpen_convex hUo hUc).mpr
    (isOperatorMonotoneOrderOn_loewnerTransform_of_forall_isOperatorConvexOrderOn
      hUo hUc hf hconv.isOperatorConvexOrderOn ht₁)

/-- **Operator monotonicity of `L_{t₁} f` on `(a, b)`.**
If `f : ℝ → ℝ` is twice continuously differentiable and operator convex on `(a, b)`, then
`loewnerTransform f t₁` is operator monotone on `(a, b)` for every `t₁ ∈ (a, b)`. -/
theorem isOperatorMonotoneOn_Ioo_loewnerTransform_of_isOperatorConvexOn
    {a b : ℝ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioo a b))
    (hconv : IsOperatorConvexOn.{u} (Ioo a b) f) {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo a b) :
    IsOperatorMonotoneOn.{u} (Ioo a b) (loewnerTransform f t₁) :=
  isOperatorMonotoneOn_loewnerTransform_of_isOperatorConvexOn
    isOpen_Ioo (convex_Ioo a b) hf hconv ht₁

/-- **Operator monotonicity of `-L_{t₁} f` from operator concavity (open convex domain).**
If `f : ℝ → ℝ` is twice continuously differentiable and operator concave on an open convex set
`U ⊆ ℝ`, then `-loewnerTransform f t₁` is operator monotone on `U` for every `t₁ ∈ U`. -/
theorem isOperatorMonotoneOn_neg_loewnerTransform_of_isOperatorConcaveOn
    {U : Set ℝ} (hUo : IsOpen U) (hUc : Convex ℝ U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f U) (hconc : IsOperatorConcaveOn.{u} U f)
    {t₁ : ℝ} (ht₁ : t₁ ∈ U) :
    IsOperatorMonotoneOn.{u} U (-loewnerTransform f t₁) := by
  rw [← loewnerTransform_neg]
  exact isOperatorMonotoneOn_loewnerTransform_of_isOperatorConvexOn
    hUo hUc hf.neg (isOperatorConcaveOn_iff_neg.mp hconc) ht₁

/-- **Operator monotonicity of `-L_{t₁} f` on `(a, b)` from operator concavity.**
If `f : ℝ → ℝ` is twice continuously differentiable and operator concave on `(a, b)`, then
`-loewnerTransform f t₁` is operator monotone on `(a, b)` for every `t₁ ∈ (a, b)`. -/
theorem isOperatorMonotoneOn_Ioo_neg_loewnerTransform_of_isOperatorConcaveOn
    {a b : ℝ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioo a b))
    (hconc : IsOperatorConcaveOn.{u} (Ioo a b) f) {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo a b) :
    IsOperatorMonotoneOn.{u} (Ioo a b) (-loewnerTransform f t₁) :=
  isOperatorMonotoneOn_neg_loewnerTransform_of_isOperatorConcaveOn
    isOpen_Ioo (convex_Ioo a b) hf hconc ht₁

end ConvexLoewnerTransform

/-! ### Shift Invariance and Operator Monotonicity of Smooth Mollifications -/

section MollificationMonotone

/-- Finite-order operator monotonicity restricts to subsets of the spectral domain. -/
theorem IsOperatorMonotoneOrderOn.mono {m : ℕ} {s t : Set ℝ} {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOrderOn m t f) (hst : s ⊆ t) :
    IsOperatorMonotoneOrderOn m s f :=
  isOperatorMonotoneOrderOn_iff.mpr fun _ _ hA hB hAs hBs hAB ↦
    isOperatorMonotoneOrderOn_iff.mp hf hA hB (hAs.trans hst) (hBs.trans hst) hAB

/-- Operator monotonicity restricts to subsets of the spectral domain. -/
theorem IsOperatorMonotoneOn.mono {s t : Set ℝ} {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{u} t f) (hst : s ⊆ t) :
    IsOperatorMonotoneOn.{u} s f :=
  isOperatorMonotoneOn_iff.mpr fun _ _ _ _ _ _ hA hB hAs hBs hAB ↦
    isOperatorMonotoneOn_iff.mp hf hA hB (hAs.trans hst) (hBs.trans hst) hAB

private lemma cfc_comp_add_right_matrix {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.IsHermitian) (f : ℝ → ℝ) (c : ℝ) :
    (M + algebraMap ℝ (Matrix (Fin m) (Fin m) ℂ) c).IsHermitian ∧
      spectrum ℝ (M + algebraMap ℝ (Matrix (Fin m) (Fin m) ℂ) c) = (· + c) '' spectrum ℝ M ∧
      cfc (fun x ↦ f (x + c)) M = cfc f (M + algebraMap ℝ (Matrix (Fin m) (Fin m) ℂ) c) := by
  classical
  let U₀ : Matrix (Fin m) (Fin m) ℂ := hM.eigenvectorUnitary
  have hU₀ : U₀ ∈ unitary (Matrix (Fin m) (Fin m) ℂ) := hM.eigenvectorUnitary.2
  let lam : Fin m → ℝ := hM.eigenvalues
  have hspecM : M = U₀ * diagonal (fun i ↦ (lam i : ℂ)) * U₀ᴴ := hM.spectral_theorem
  have hU_mul : U₀ * U₀ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU₀
  have hshift_eq : M + algebraMap ℝ (Matrix (Fin m) (Fin m) ℂ) c =
      U₀ * diagonal (fun i ↦ ((lam i + c : ℝ) : ℂ)) * U₀ᴴ := by
    have h1 : algebraMap ℝ (Matrix (Fin m) (Fin m) ℂ) c =
        U₀ * diagonal (fun _ : Fin m ↦ (c : ℂ)) * U₀ᴴ := by
      have hdiag : diagonal (fun _ : Fin m ↦ (c : ℂ)) =
          algebraMap ℝ (Matrix (Fin m) (Fin m) ℂ) c := by
        ext i j; by_cases h : i = j <;> simp [h, Algebra.algebraMap_eq_smul_one]
      rw [hdiag, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hU_mul]
    conv_lhs => rw [hspecM, h1]
    rw [← Matrix.add_mul, ← Matrix.mul_add]
    congr 2
    ext i j; by_cases h : i = j <;> simp [h]
  refine ⟨hM.add (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate_algebraMap (R := ℝ) c)),
    ?_, ?_⟩
  · rw [hshift_eq, spectrum_unitary_diagonal hU₀, hM.spectrum_real_eq_range_eigenvalues]
    exact Set.range_comp (· + c) hM.eigenvalues
  · conv_lhs => rw [hspecM]
    rw [hshift_eq, cfc_unitary_diagonal hU₀ lam (fun x ↦ f (x + c)),
      cfc_unitary_diagonal hU₀ (fun i ↦ lam i + c) f]

/-- Translating the argument by `c : ℝ` preserves finite-order operator monotonicity whenever
`· + c` maps `s` into `t`. -/
theorem IsOperatorMonotoneOrderOn.comp_add_right {m : ℕ} {s t : Set ℝ} {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOrderOn m t f) {c : ℝ} (hc : MapsTo (· + c) s t) :
    IsOperatorMonotoneOrderOn m s (fun x ↦ f (x + c)) := by
  rw [isOperatorMonotoneOrderOn_iff] at hf ⊢
  intro A B hA hB hAs hBs hAB
  obtain ⟨hAc, hAs_c, hcfcA⟩ := cfc_comp_add_right_matrix hA f c
  obtain ⟨hBc, hBs_c, hcfcB⟩ := cfc_comp_add_right_matrix hB f c
  rw [hcfcA, hcfcB]
  refine hf hAc hBc (hAs_c ▸ (hc.mono_left hAs).image_subset)
    (hBs_c ▸ (hc.mono_left hBs).image_subset) ?_
  rw [Matrix.le_iff] at hAB ⊢
  simpa [add_sub_add_right_eq_sub] using hAB

/-- Nonnegative right shifts preserve finite-order operator monotonicity on `(0, ∞)`. -/
theorem IsOperatorMonotoneOrderOn.add_right_Ioi {m : ℕ} {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOrderOn m (Ioi 0) f) {c : ℝ} (hc : 0 ≤ c) :
    IsOperatorMonotoneOrderOn m (Ioi 0) (fun x ↦ f (x + c)) :=
  hf.comp_add_right fun _ hx ↦ add_pos_of_pos_of_nonneg hx hc

/-- Translating the argument by `c : ℝ` preserves `C⋆`-algebra operator monotonicity onto any open
convex domain `s` mapped into `t` by `· + c`. -/
theorem IsOperatorMonotoneOn.comp_add_right {s t : Set ℝ}
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s) {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{u} t f) {c : ℝ} (hc : MapsTo (· + c) s t) :
    IsOperatorMonotoneOn.{u} s (fun x ↦ f (x + c)) :=
  (isOperatorMonotoneOn_iff_forall_order_of_isOpen_convex hs_open hs_conv).mpr fun m ↦
    (hf.isOperatorMonotoneOrderOn m).comp_add_right hc

/-- Nonnegative right shifts preserve `C⋆`-algebra operator monotonicity on `(0, ∞)`. -/
theorem IsOperatorMonotoneOn.add_right_Ioi {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f) {c : ℝ} (hc : 0 ≤ c) :
    IsOperatorMonotoneOn.{u} (Ioi 0) (fun x ↦ f (x + c)) :=
  hf.comp_add_right isOpen_Ioi (convex_Ioi 0) fun _ hx ↦ add_pos_of_pos_of_nonneg hx hc

private lemma isOperatorConcaveOrderOn_comp_add_right {m : ℕ} {s t : Set ℝ} {f : ℝ → ℝ}
    (hf : IsOperatorConcaveOrderOn m t f) {c : ℝ} (hc : MapsTo (· + c) s t) :
    IsOperatorConcaveOrderOn m s (fun x ↦ f (x + c)) := by
  rw [isOperatorConcaveOrderOn_iff] at hf ⊢
  intro A B hA hB hAs hBs r hr
  let C : Matrix (Fin m) (Fin m) ℂ := algebraMap ℝ _ c
  obtain ⟨hAc, hAs_c, hcfcA⟩ := cfc_comp_add_right_matrix hA f c
  obtain ⟨hBc, hBs_c, hcfcB⟩ := cfc_comp_add_right_matrix hB f c
  have hcomb : (r • A + (1 - r) • B).IsHermitian :=
    isHermitian_iff_isSelfAdjoint.mpr
      (((IsSelfAdjoint.all r).smul hA.isSelfAdjoint).add
        ((IsSelfAdjoint.all (1 - r)).smul hB.isSelfAdjoint))
  obtain ⟨-, -, hcfc_comb⟩ := cfc_comp_add_right_matrix hcomb f c
  have hlin : r • (A + C) + (1 - r) • (B + C) = r • A + (1 - r) • B + C := by
    ext i j; simp [C, Algebra.algebraMap_eq_smul_one, Complex.real_smul]; ring
  rw [hcfcA, hcfcB, hcfc_comb, ← hlin]
  exact hf hAc hBc (hAs_c ▸ (hc.mono_left hAs).image_subset)
    (hBs_c ▸ (hc.mono_left hBs).image_subset) hr

private lemma re_dotProduct_cfc_unitary_diagonal {m : ℕ} {U₀ : Matrix (Fin m) (Fin m) ℂ}
    (hU₀ : U₀ ∈ unitary (Matrix (Fin m) (Fin m) ℂ)) (lam : Fin m → ℝ) (h : ℝ → ℝ)
    (v : Fin m → ℂ) :
    RCLike.re (star v ⬝ᵥ (cfc h (U₀ * diagonal (fun i ↦ (lam i : ℂ)) * U₀ᴴ) *ᵥ v)) =
      ∑ i : Fin m, h (lam i) * ‖(U₀ᴴ *ᵥ v) i‖ ^ 2 := by
  rw [cfc_unitary_diagonal hU₀ lam h]
  let D : Matrix (Fin m) (Fin m) ℂ := diagonal (fun i ↦ (h (lam i) : ℂ))
  let w : Fin m → ℂ := U₀ᴴ *ᵥ v
  have hmv : (U₀ * D * U₀ᴴ) *ᵥ v = U₀ *ᵥ (D *ᵥ w) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
  have hsw : star v ᵥ* U₀ = star w := by
    ext i
    simp [w, vecMul, mulVec, dotProduct, mul_comm]
  have hdot : star v ⬝ᵥ (U₀ *ᵥ (D *ᵥ w)) =
      ∑ i : Fin m, ((h (lam i) * ‖w i‖ ^ 2 : ℝ) : ℂ) := by
    rw [dotProduct_mulVec, hsw]
    simp only [D, mulVec_diagonal, dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, mul_comm (star (w i)) _, mul_assoc, RCLike.star_def, RCLike.conj_mul]
    push_cast
    rfl
  rw [hmv, hdot, ← Complex.ofReal_sum]
  rfl

private lemma re_dotProduct_cfc_eq_integral {m : ℕ} {U : Set ℝ} {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc (-1 : ℝ) 1)) {F : ℝ → ℝ → ℝ}
    (hF : ∀ x ∈ U, ContinuousOn (fun y ↦ F y x) (Icc (-1 : ℝ) 1))
    {g : ℝ → ℝ} (hg : EqOn g (fun x ↦ ∫ y in (-1 : ℝ)..1, F y x * φ y) U)
    {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.IsHermitian) (hMs : spectrum ℝ M ⊆ U)
    (v : Fin m → ℂ) :
    IntervalIntegrable (fun y ↦ RCLike.re (star v ⬝ᵥ (cfc (F y) M *ᵥ v)) * φ y) volume (-1) 1 ∧
      RCLike.re (star v ⬝ᵥ (cfc g M *ᵥ v)) =
        ∫ y in (-1 : ℝ)..1, RCLike.re (star v ⬝ᵥ (cfc (F y) M *ᵥ v)) * φ y := by
  classical
  let U₀ : Matrix (Fin m) (Fin m) ℂ := hM.eigenvectorUnitary
  have hU₀ : U₀ ∈ unitary (Matrix (Fin m) (Fin m) ℂ) := hM.eigenvectorUnitary.2
  let lam : Fin m → ℝ := hM.eigenvalues
  have hspecM : M = U₀ * diagonal (fun i ↦ (lam i : ℂ)) * U₀ᴴ := hM.spectral_theorem
  have hquad (h : ℝ → ℝ) :
      RCLike.re (star v ⬝ᵥ (cfc h M *ᵥ v)) = ∑ i : Fin m, h (lam i) * ‖(U₀ᴴ *ᵥ v) i‖ ^ 2 := by
    conv_lhs => rw [hspecM]
    exact re_dotProduct_cfc_unitary_diagonal hU₀ lam h v
  have hlam_mem : ∀ i : Fin m, lam i ∈ U :=
    fun i ↦ hMs (hM.eigenvalues_mem_spectrum_real i)
  have hint_i : ∀ i : Fin m,
      IntervalIntegrable (fun y ↦ (F y (lam i) * φ y) * ‖(U₀ᴴ *ᵥ v) i‖ ^ 2) volume (-1) 1 := by
    intro i
    have hcont : ContinuousOn (fun y ↦ F y (lam i) * φ y) (Icc (-1 : ℝ) 1) :=
      (hF (lam i) (hlam_mem i)).mul hφ
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
      (hcont.integrableOn_compact isCompact_Icc)).mul_const _
  have hfun_eq : (fun y ↦ RCLike.re (star v ⬝ᵥ (cfc (F y) M *ᵥ v)) * φ y) =
      fun y ↦ ∑ i : Fin m, (F y (lam i) * φ y) * ‖(U₀ᴴ *ᵥ v) i‖ ^ 2 := by
    ext y
    rw [hquad (F y), Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum_fn : (∑ i : Fin m, fun y ↦ (F y (lam i) * φ y) * ‖(U₀ᴴ *ᵥ v) i‖ ^ 2) =
      fun y ↦ ∑ i : Fin m, (F y (lam i) * φ y) * ‖(U₀ᴴ *ᵥ v) i‖ ^ 2 := by
    ext y; simp
  refine ⟨by rw [hfun_eq, ← hsum_fn]; exact IntervalIntegrable.sum Finset.univ fun i _ ↦ hint_i i,
    ?_⟩
  rw [hquad g, hfun_eq, intervalIntegral.integral_finsetSum fun i _ ↦ hint_i i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_mul_const, hg (hlam_mem i)]

private lemma posSemidef_of_re_quadForm_nonneg {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.IsHermitian) (hre : ∀ v : Fin m → ℂ, 0 ≤ RCLike.re (star v ⬝ᵥ (M *ᵥ v))) :
    M.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hM fun v ↦ ?_
  have him : (star v ⬝ᵥ (M *ᵥ v)).im = 0 := by
    have hconj := congrArg Complex.im (hM.star_dotProduct_mulVec_comm v v)
    simp only [Complex.star_def, Complex.conj_im] at hconj; linarith
  exact RCLike.nonneg_iff.mpr ⟨hre v, him⟩

private lemma isOperatorMonotoneOrderOn_of_eqOn_integral {m : ℕ} {U : Set ℝ} {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Icc (-1 : ℝ) 1)) (hφ_nn : ∀ y ∈ Icc (-1 : ℝ) 1, 0 ≤ φ y)
    {F : ℝ → ℝ → ℝ} (hF_cont : ∀ x ∈ U, ContinuousOn (fun y ↦ F y x) (Icc (-1 : ℝ) 1))
    (hF_mono : ∀ y ∈ Icc (-1 : ℝ) 1, IsOperatorMonotoneOrderOn m U (F y))
    {g : ℝ → ℝ} (hg : EqOn g (fun x ↦ ∫ y in (-1 : ℝ)..1, F y x * φ y) U) :
    IsOperatorMonotoneOrderOn m U g := by
  rw [isOperatorMonotoneOrderOn_iff]
  intro A B hA hB hAs hBs hAB
  rw [Matrix.le_iff]
  have hcfc_sub_herm : (cfc g B - cfc g A).IsHermitian :=
    (cfc_predicate (p := IsSelfAdjoint) g B).sub (cfc_predicate (p := IsSelfAdjoint) g A)
  refine posSemidef_of_re_quadForm_nonneg hcfc_sub_herm fun v ↦ ?_
  obtain ⟨hintA, heqA⟩ := re_dotProduct_cfc_eq_integral hφ_cont hF_cont hg hA hAs v
  obtain ⟨hintB, heqB⟩ := re_dotProduct_cfc_eq_integral hφ_cont hF_cont hg hB hBs v
  rw [sub_mulVec, dotProduct_sub, map_sub, sub_nonneg, heqA, heqB]
  refine intervalIntegral.integral_mono_on (by norm_num) hintA hintB fun y hy ↦ ?_
  have hle_y := isOperatorMonotoneOrderOn_iff.mp (hF_mono y hy) hA hB hAs hBs hAB
  have hnn_y := (Matrix.le_iff.mp hle_y).re_dotProduct_nonneg v
  rw [sub_mulVec, dotProduct_sub, map_sub, sub_nonneg] at hnn_y
  exact mul_le_mul_of_nonneg_right hnn_y (hφ_nn y hy)

private lemma isOperatorConcaveOrderOn_of_eqOn_integral {m : ℕ} {U : Set ℝ} (hUc : Convex ℝ U)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Icc (-1 : ℝ) 1))
    (hφ_nn : ∀ y ∈ Icc (-1 : ℝ) 1, 0 ≤ φ y)
    {F : ℝ → ℝ → ℝ} (hF_cont : ∀ x ∈ U, ContinuousOn (fun y ↦ F y x) (Icc (-1 : ℝ) 1))
    (hF_conc : ∀ y ∈ Icc (-1 : ℝ) 1, IsOperatorConcaveOrderOn m U (F y))
    {g : ℝ → ℝ} (hg : EqOn g (fun x ↦ ∫ y in (-1 : ℝ)..1, F y x * φ y) U) :
    IsOperatorConcaveOrderOn m U g := by
  rw [isOperatorConcaveOrderOn_iff]
  intro A B hA hB hAs hBs r hr
  let C : Matrix (Fin m) (Fin m) ℂ := r • A + (1 - r) • B
  have hC : C.IsHermitian :=
    isHermitian_iff_isSelfAdjoint.mpr
      (((IsSelfAdjoint.all r).smul hA.isSelfAdjoint).add
        ((IsSelfAdjoint.all (1 - r)).smul hB.isSelfAdjoint))
  have hCs : spectrum ℝ C ⊆ U := spectrum_convex_combo_subset hUc hA hB hAs hBs hr
  rw [Matrix.le_iff]
  have hsub_herm : (cfc g C - (r • cfc g A + (1 - r) • cfc g B)).IsHermitian :=
    (cfc_predicate (p := IsSelfAdjoint) g C).sub
      (isHermitian_iff_isSelfAdjoint.mpr
        (((IsSelfAdjoint.all r).smul (cfc_predicate g A)).add
          ((IsSelfAdjoint.all (1 - r)).smul (cfc_predicate g B))))
  refine posSemidef_of_re_quadForm_nonneg hsub_herm fun v ↦ ?_
  obtain ⟨hintA, heqA⟩ := re_dotProduct_cfc_eq_integral hφ_cont hF_cont hg hA hAs v
  obtain ⟨hintB, heqB⟩ := re_dotProduct_cfc_eq_integral hφ_cont hF_cont hg hB hBs v
  obtain ⟨hintC, heqC⟩ := re_dotProduct_cfc_eq_integral hφ_cont hF_cont hg hC hCs v
  have hquad_lin (P Q : Matrix (Fin m) (Fin m) ℂ) :
      RCLike.re (star v ⬝ᵥ ((r • P + (1 - r) • Q) *ᵥ v)) =
        r * RCLike.re (star v ⬝ᵥ (P *ᵥ v)) + (1 - r) * RCLike.re (star v ⬝ᵥ (Q *ᵥ v)) := by
    simp [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, Complex.real_smul]
  rw [sub_mulVec, dotProduct_sub, map_sub, sub_nonneg, hquad_lin, heqA, heqB, heqC,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hintA.const_mul r) (hintB.const_mul (1 - r))]
  refine intervalIntegral.integral_mono_on (by norm_num)
    ((hintA.const_mul r).add (hintB.const_mul (1 - r))) hintC fun y hy ↦ ?_
  have hle_y := isOperatorConcaveOrderOn_iff.mp (hF_conc y hy) hA hB hAs hBs hr
  have hnn_y := (Matrix.le_iff.mp hle_y).re_dotProduct_nonneg v
  rw [sub_mulVec, dotProduct_sub, map_sub, sub_nonneg, hquad_lin] at hnn_y
  calc
    r * (RCLike.re (star v ⬝ᵥ (cfc (F y) A *ᵥ v)) * φ y) +
        (1 - r) * (RCLike.re (star v ⬝ᵥ (cfc (F y) B *ᵥ v)) * φ y)
      = (r * RCLike.re (star v ⬝ᵥ (cfc (F y) A *ᵥ v)) +
          (1 - r) * RCLike.re (star v ⬝ᵥ (cfc (F y) B *ᵥ v))) * φ y := by ring
    _ ≤ RCLike.re (star v ⬝ᵥ (cfc (F y) C *ᵥ v)) * φ y :=
      mul_le_mul_of_nonneg_right hnn_y (hφ_nn y hy)

/-- **Shifted half-line mollification preserves operator monotonicity on `(0, ∞)`.**
If `φ` is a smooth unit mollifier and `f` is operator monotone on `(0, ∞)`, then for every
`n : ℕ`, `halfLineSmoothApprox f φ n` is operator monotone on `(0, ∞)`. -/
theorem isOperatorMonotoneOn_halfLineSmoothApprox {f φ : ℝ → ℝ}
    (hφ : IsSmoothUnitMollifier φ) (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f) (n : ℕ) :
    IsOperatorMonotoneOn.{u} (Ioi 0) (halfLineSmoothApprox f φ n) := by
  have hf_cont : ContinuousOn f (Ioi 0) := hf.continuousOn isOpen_Ioi
  have hn_pos : 0 < (n : ℝ) + 1 := Nat.cast_add_one_pos n
  refine isOperatorMonotoneOn_Ioi_iff_forall_order.mpr fun m ↦ ?_
  refine isOperatorMonotoneOrderOn_of_eqOn_integral hφ.continuous.continuousOn
    (fun y _ ↦ hφ.nonneg y)
    (F := fun y x ↦ f (x + (2 - y) / ((n : ℝ) + 1))) ?_ ?_
    (fun x _ ↦ halfLineSmoothApprox_def f φ n x)
  · intro x hx
    refine hf_cont.comp
      (continuous_const.add ((continuous_const.sub continuous_id).div_const _)).continuousOn ?_
    intro y hy
    exact add_pos hx (div_pos (by linarith [hy.2]) hn_pos)
  · intro y hy
    exact (hf.isOperatorMonotoneOrderOn m).add_right_Ioi (div_nonneg (by linarith [hy.2]) hn_pos.le)

/-- **Shifted half-line mollification of an operator monotone function on `(0, ∞)` is operator
concave on `(0, ∞)`.** -/
theorem isOperatorConcaveOn_halfLineSmoothApprox {f φ : ℝ → ℝ}
    (hφ : IsSmoothUnitMollifier φ) (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f) (n : ℕ) :
    IsOperatorConcaveOn.{u} (Ioi 0) (halfLineSmoothApprox f φ n) :=
  (isOperatorMonotoneOn_halfLineSmoothApprox hφ hf n).isOperatorConcaveOn_Ioi

/-- **Interval regularisation preserves operator monotonicity on `(a + ε, b - ε)`.**
If `φ` is a smooth unit mollifier, `f` is operator monotone on `(0, ∞)`, `(a, b) ⊆ (0, ∞)`, and
`0 < ε < (b - a) / 2`, then `intervalRegularisation f φ a b ε` is operator monotone on
`(a + ε, b - ε)`. -/
theorem isOperatorMonotoneOn_intervalRegularisation {f φ : ℝ → ℝ}
    (hφ : IsSmoothUnitMollifier φ) (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f)
    {a b ε : ℝ} (hab : a < b) (hsub : Ioo a b ⊆ Ioi 0)
    (hε : 0 < ε) (hε_lt : ε < (b - a) / 2) :
    IsOperatorMonotoneOn.{u} (Ioo (a + ε) (b - ε)) (intervalRegularisation f φ a b ε) := by
  have hf_cont : ContinuousOn f (Ioi 0) := hf.continuousOn isOpen_Ioi
  have hf_loc : LocallyIntegrableOn f (Ioi 0) volume :=
    hf_cont.locallyIntegrableOn measurableSet_Ioi
  have hshift_mem : ∀ ⦃x y : ℝ⦄, x ∈ Ioo (a + ε) (b - ε) → y ∈ Icc (-1 : ℝ) 1 →
      x + -(ε * y) ∈ Ioi (0 : ℝ) := by
    intro x y hx hy
    exact hsub ⟨by nlinarith [hx.1, hy.2, hε], by nlinarith [hx.2, hy.1, hε]⟩
  refine isOperatorMonotoneOn_Ioo_iff_forall_order.mpr fun m ↦ ?_
  refine isOperatorMonotoneOrderOn_of_eqOn_integral hφ.continuous.continuousOn
    (fun y _ ↦ hφ.nonneg y) (F := fun y x ↦ f (x + -(ε * y))) ?_ ?_ ?_
  · intro x hx
    exact hf_cont.comp
      (continuous_const.add (continuous_const.mul continuous_id).neg).continuousOn
      fun y hy ↦ hshift_mem hx hy
  · intro y hy
    exact (hf.isOperatorMonotoneOrderOn m).comp_add_right fun x hx ↦ hshift_mem hx hy
  · intro x hx
    simpa [sub_eq_add_neg] using
      intervalRegularisation_eq_integral_Icc hφ hf_loc hab hsub hε hε_lt hx

/-- **Interval regularisation of an operator monotone function on `(0, ∞)` is operator concave on
`(a + ε, b - ε)`.** -/
theorem isOperatorConcaveOn_intervalRegularisation {f φ : ℝ → ℝ}
    (hφ : IsSmoothUnitMollifier φ) (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f)
    {a b ε : ℝ} (hab : a < b) (hsub : Ioo a b ⊆ Ioi 0)
    (hε : 0 < ε) (hε_lt : ε < (b - a) / 2) :
    IsOperatorConcaveOn.{u} (Ioo (a + ε) (b - ε)) (intervalRegularisation f φ a b ε) := by
  have hf_cont : ContinuousOn f (Ioi 0) := hf.continuousOn isOpen_Ioi
  have hf_loc : LocallyIntegrableOn f (Ioi 0) volume :=
    hf_cont.locallyIntegrableOn measurableSet_Ioi
  have hf_conc : IsOperatorConcaveOn.{u} (Ioi 0) f := hf.isOperatorConcaveOn_Ioi
  have hshift_mem : ∀ ⦃x y : ℝ⦄, x ∈ Ioo (a + ε) (b - ε) → y ∈ Icc (-1 : ℝ) 1 →
      x + -(ε * y) ∈ Ioi (0 : ℝ) := by
    intro x y hx hy
    exact hsub ⟨by nlinarith [hx.1, hy.2, hε], by nlinarith [hx.2, hy.1, hε]⟩
  refine isOperatorConcaveOn_Ioo_iff_forall_order.mpr fun m ↦ ?_
  refine isOperatorConcaveOrderOn_of_eqOn_integral (convex_Ioo (a + ε) (b - ε))
    hφ.continuous.continuousOn (fun y _ ↦ hφ.nonneg y)
    (F := fun y x ↦ f (x + -(ε * y))) ?_ ?_ ?_
  · intro x hx
    exact hf_cont.comp
      (continuous_const.add (continuous_const.mul continuous_id).neg).continuousOn
      fun y hy ↦ hshift_mem hx hy
  · intro y hy
    exact isOperatorConcaveOrderOn_comp_add_right (hf_conc.isOperatorConcaveOrderOn m)
      fun x hx ↦ hshift_mem hx hy
  · intro x hx
    simpa [sub_eq_add_neg] using
      intervalRegularisation_eq_integral_Icc hφ hf_loc hab hsub hε hε_lt hx

end MollificationMonotone

/-! ### Differentiability and Operator Monotonicity of `-L_{t₁} f` on `(0, ∞)` -/

section HalfLineDividedDifference

private lemma hasDerivAt_and_isOperatorMonotoneOn_neg_loewnerTransform_aux
    {f : ℝ → ℝ} (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f) {t₁ : ℝ} (ht₁ : 0 < t₁) :
    DifferentiableAt ℝ f t₁ ∧
      IsOperatorMonotoneOn.{u} (Ioi 0) (-loewnerTransform f t₁) := by
  have hf_cont : ContinuousOn f (Ioi 0) := hf.continuousOn isOpen_Ioi
  have hφ : IsSmoothUnitMollifier standardMollifier := isSmoothUnitMollifier_standardMollifier
  let f_seq : ℕ → ℝ → ℝ := halfLineSmoothApprox f standardMollifier
  have hL_mono : ∀ n : ℕ, IsOperatorMonotoneOn.{u} (Ioi 0) (-loewnerTransform (f_seq n) t₁) := by
    intro n
    have hcd2 : ContDiffOn ℝ 2 (f_seq n) (Ioi 0) :=
      (contDiffOn_top_halfLineSmoothApprox hφ hf_cont n).of_le (by simp)
    exact isOperatorMonotoneOn_neg_loewnerTransform_of_isOperatorConcaveOn
      isOpen_Ioi (convex_Ioi 0) hcd2 (isOperatorConcaveOn_halfLineSmoothApprox hφ hf n) ht₁
  have hg_mono : ∀ n : ℕ, MonotoneOn (-loewnerTransform (f_seq n) t₁) (Ioi 0) :=
    fun n ↦ ((hL_mono n).isOperatorMonotoneOrderOn 1).monotoneOn zero_lt_one
  have htend_ne : ∀ ⦃t : ℝ⦄, 0 < t → t ≠ t₁ →
      Tendsto (fun n : ℕ ↦ (-loewnerTransform (f_seq n) t₁) t) atTop
        (𝓝 (-((f t - f t₁) / (t - t₁)))) := by
    intro t ht hne
    have hlim_t := tendsto_halfLineSmoothApprox hφ hf_cont ht
    have hlim_t₁ := tendsto_halfLineSmoothApprox hφ hf_cont ht₁
    have hquot : Tendsto (fun n : ℕ ↦ -((f_seq n t - f_seq n t₁) / (t - t₁))) atTop
        (𝓝 (-((f t - f t₁) / (t - t₁)))) :=
      ((hlim_t.sub hlim_t₁).div_const (t - t₁)).neg
    exact hquot.congr fun n ↦ by rw [Pi.neg_apply, loewnerTransform_of_ne (f_seq n) hne]
  let a : ℝ := t₁ / 2
  let b : ℝ := 2 * t₁
  have ha_pos : 0 < a := half_pos ht₁
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have hat₁ : a < t₁ := half_lt_self ht₁
  have ht₁b : t₁ < b := lt_two_mul_self ht₁
  let L_a : ℝ := -((f a - f t₁) / (a - t₁))
  let L_b : ℝ := -((f b - f t₁) / (b - t₁))
  have hev_a : ∀ᶠ n : ℕ in atTop, L_a - 1 ≤ (-loewnerTransform (f_seq n) t₁) a :=
    (htend_ne ha_pos hat₁.ne).eventually (Ici_mem_nhds (by linarith))
  have hev_b : ∀ᶠ n : ℕ in atTop, (-loewnerTransform (f_seq n) t₁) b ≤ L_b + 1 :=
    (htend_ne hb_pos ht₁b.ne').eventually (Iic_mem_nhds (by linarith))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hev_a.and hev_b)
  have hmem_Icc : ∀ k : ℕ,
      (-loewnerTransform (f_seq (k + N₀)) t₁) t₁ ∈ Icc (L_a - 1) (L_b + 1) := by
    intro k
    obtain ⟨hlo, hhi⟩ := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
    exact ⟨hlo.trans (hg_mono (k + N₀) ha_pos ht₁ hat₁.le),
      (hg_mono (k + N₀) ht₁ hb_pos ht₁b.le).trans hhi⟩
  obtain ⟨c, -, σ, hσ_mono, hσ_tend⟩ := isCompact_Icc.tendsto_subseq hmem_Icc
  let ψ : ℕ → ℕ := fun k ↦ σ k + N₀
  have hψ_mono : StrictMono ψ := fun i j hij ↦ Nat.add_lt_add_right (hσ_mono hij) N₀
  let G : ℝ → ℝ := fun t ↦ if t = t₁ then c else -((f t - f t₁) / (t - t₁))
  have hG_tend : ∀ t ∈ Ioi (0 : ℝ),
      Tendsto (fun k : ℕ ↦ (-loewnerTransform (f_seq (ψ k)) t₁) t) atTop (𝓝 (G t)) := by
    intro t ht
    by_cases h : t = t₁
    · subst h
      rw [show G t = c from ite_eq_left rfl]
      exact hσ_tend
    · rw [show G t = -((f t - f t₁) / (t - t₁)) from ite_eq_right h]
      exact (htend_ne ht h).comp hψ_mono.tendsto_atTop
  have hG_mono : IsOperatorMonotoneOn.{u} (Ioi 0) G :=
    isOperatorMonotoneOn_of_tendsto isOpen_Ioi (convex_Ioi 0)
      (Eventually.of_forall fun k ↦ hL_mono (ψ k)) hG_tend
  have hG_at : ContinuousAt G t₁ :=
    ((hG_mono.continuousOn isOpen_Ioi) t₁ ht₁).continuousAt (isOpen_Ioi.mem_nhds ht₁)
  have hG_nhds : Tendsto G (𝓝[≠] t₁) (𝓝 c) := by
    simpa [G] using hG_at.tendsto.mono_left nhdsWithin_le_nhds
  have hslope_tend : Tendsto (slope f t₁) (𝓝[≠] t₁) (𝓝 (-c)) := by
    refine hG_nhds.neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ t₁)
    simp [G, ht, slope_def_field]
  have hderiv_f : HasDerivAt f (-c) t₁ := hasDerivAt_iff_tendsto_slope.mpr hslope_tend
  have hG_eq : EqOn G (-loewnerTransform f t₁) (Ioi 0) := by
    intro t _
    by_cases h : t = t₁
    · subst h
      simp [G, loewnerTransform_self, hderiv_f.deriv]
    · simp [G, h, loewnerTransform_of_ne f h]
  exact ⟨hderiv_f.differentiableAt, hG_mono.congr hG_eq⟩

/-- **Differentiability and operator monotonicity of `-L_{t₁} f` on `(0, ∞)`.**
Every operator monotone function `f : ℝ → ℝ` on `(0, ∞)` is differentiable on `(0, ∞)`, and for
every `t₁ > 0`, `-loewnerTransform f t₁` is operator monotone on `(0, ∞)`. -/
theorem differentiableOn_and_isOperatorMonotoneOn_neg_loewnerTransform_of_isOperatorMonotoneOn
    {f : ℝ → ℝ} (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f) :
    DifferentiableOn ℝ f (Ioi 0) ∧
      ∀ ⦃t₁ : ℝ⦄, 0 < t₁ → IsOperatorMonotoneOn.{u} (Ioi 0) (-loewnerTransform f t₁) :=
  ⟨fun _ ht₁ ↦ (hasDerivAt_and_isOperatorMonotoneOn_neg_loewnerTransform_aux
      hf ht₁).1.differentiableWithinAt,
    fun _ ht₁ ↦ (hasDerivAt_and_isOperatorMonotoneOn_neg_loewnerTransform_aux hf ht₁).2⟩

/-- Every operator monotone function on `(0, ∞)` is differentiable on `(0, ∞)`. -/
theorem IsOperatorMonotoneOn.differentiableOn_Ioi {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f) :
    DifferentiableOn ℝ f (Ioi 0) :=
  (differentiableOn_and_isOperatorMonotoneOn_neg_loewnerTransform_of_isOperatorMonotoneOn hf).1

/-- Every operator monotone function on `(0, ∞)` is continuously differentiable (`C¹`) on
`(0, ∞)`. -/
theorem IsOperatorMonotoneOn.contDiffOn_one_Ioi {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f) :
    ContDiffOn ℝ 1 f (Ioi 0) :=
  contDiffOn_one_of_concaveOn_differentiableOn isOpen_Ioi (convex_Ioi 0)
    ((hf.isOperatorConcaveOn_Ioi.isOperatorConcaveOrderOn 1).concaveOn zero_lt_one (convex_Ioi 0))
    hf.differentiableOn_Ioi

/-- For any operator monotone function `f` on `(0, ∞)` and `t₁ > 0`, `-loewnerTransform f t₁` is
operator monotone on `(0, ∞)`. -/
theorem IsOperatorMonotoneOn.isOperatorMonotoneOn_neg_loewnerTransform_Ioi {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f) {t₁ : ℝ} (ht₁ : 0 < t₁) :
    IsOperatorMonotoneOn.{u} (Ioi 0) (-loewnerTransform f t₁) :=
  (differentiableOn_and_isOperatorMonotoneOn_neg_loewnerTransform_of_isOperatorMonotoneOn hf).2 ht₁

/-- **Positive half-line form of operator monotonicity of `-L_{t₁} f`.**
If `f` maps `(0, ∞)` into `(0, ∞)` and is operator monotone on `(0, ∞)`, then `f` is differentiable
on `(0, ∞)` and for every `t₁ > 0`, `-loewnerTransform f t₁` is operator monotone on `(0, ∞)` while
`loewnerTransform f t₁` maps `(0, ∞)` into `[0, f t₁ / t₁]`. -/
theorem differentiableOn_and_isOperatorMonotoneOn_neg_loewnerTransform_of_mapsTo_Ioi
    {f : ℝ → ℝ} (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f)
    (hf_pos : MapsTo f (Ioi 0) (Ioi 0)) :
    DifferentiableOn ℝ f (Ioi 0) ∧
      ∀ ⦃t₁ : ℝ⦄, 0 < t₁ →
        IsOperatorMonotoneOn.{u} (Ioi 0) (-loewnerTransform f t₁) ∧
          MapsTo (loewnerTransform f t₁) (Ioi 0) (Icc 0 (f t₁ / t₁)) := by
  refine ⟨hf.differentiableOn_Ioi,
    fun t₁ ht₁ ↦ ⟨hf.isOperatorMonotoneOn_neg_loewnerTransform_Ioi ht₁, ?_⟩⟩
  have hf_mono : MonotoneOn f (Ioi 0) :=
    (hf.isOperatorMonotoneOrderOn 1).monotoneOn zero_lt_one
  have hnegL_mono : MonotoneOn (-loewnerTransform f t₁) (Ioi 0) :=
    ((hf.isOperatorMonotoneOn_neg_loewnerTransform_Ioi ht₁).isOperatorMonotoneOrderOn 1).monotoneOn
      zero_lt_one
  intro t (ht : 0 < t)
  have hupper : loewnerTransform f t₁ t ≤ f t₁ / t₁ := by
    have htend_rhs : Tendsto (fun u : ℝ ↦ f t₁ / (t₁ - u)) (𝓝[>] 0) (𝓝 (f t₁ / t₁)) := by
      have hc : Tendsto (fun u : ℝ ↦ t₁ - u) (𝓝 0) (𝓝 (t₁ - 0)) :=
        continuousAt_const.sub continuousAt_id
      rw [sub_zero] at hc
      exact (tendsto_const_nhds.div hc ht₁.ne').mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto htend_rhs ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min ht ht₁)] with u ⟨hu_pos, hu_lt⟩
    have hu_t : u < t := hu_lt.trans_le (min_le_left t t₁)
    have hu_t₁ : u < t₁ := hu_lt.trans_le (min_le_right t t₁)
    have hanti : loewnerTransform f t₁ t ≤ loewnerTransform f t₁ u :=
      neg_le_neg_iff.mp (hnegL_mono hu_pos ht hu_t.le)
    have hfu_pos : 0 < f u := hf_pos hu_pos
    have hquot_eq : loewnerTransform f t₁ u = (f t₁ - f u) / (t₁ - u) := by
      rw [loewnerTransform_of_ne f hu_t₁.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    exact hanti.trans (hquot_eq.trans_le
      (div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hu_t₁).le))
  have hlower : 0 ≤ loewnerTransform f t₁ t := by
    have hanti : loewnerTransform f t₁ (t + t₁) ≤ loewnerTransform f t₁ t :=
      neg_le_neg_iff.mp (hnegL_mono ht (add_pos ht ht₁) (by linarith))
    have hne : t + t₁ ≠ t₁ := by linarith
    have hnn : 0 ≤ loewnerTransform f t₁ (t + t₁) := by
      rw [loewnerTransform_of_ne f hne]
      exact div_nonneg (sub_nonneg.mpr (hf_mono ht₁ (add_pos ht ht₁) (by linarith)))
        (by linarith)
    exact hnn.trans hanti
  exact ⟨hlower, hupper⟩

end HalfLineDividedDifference

/-! ### Smooth `C^∞` Operator Monotone Approximation with Value and Derivative Convergence -/

section SmoothApproximationCorollary

/-- **Global `C^∞` operator monotone approximation on `(0, ∞)` via `halfLineSmoothApprox`.**
For any smooth unit mollifier `φ` and any operator monotone function `f` on `(0, ∞)`, `f` is `C¹`
on `(0, ∞)` and the smooth sequence `n ↦ halfLineSmoothApprox f φ n` consists of `C^∞` operator
monotone functions on `(0, ∞)` converging pointwise to `f` together with their first derivatives at
every `t > 0`. -/
theorem tendsto_and_tendsto_deriv_halfLineSmoothApprox_of_isOperatorMonotoneOn
    {f φ : ℝ → ℝ} (hφ : IsSmoothUnitMollifier φ)
    (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f) :
    ContDiffOn ℝ 1 f (Ioi 0) ∧
      (∀ n : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (halfLineSmoothApprox f φ n) (Ioi 0)) ∧
      (∀ n : ℕ, IsOperatorMonotoneOn.{u} (Ioi 0) (halfLineSmoothApprox f φ n)) ∧
      (∀ ⦃t : ℝ⦄, 0 < t →
        Tendsto (fun n : ℕ ↦ halfLineSmoothApprox f φ n t) atTop (𝓝 (f t))) ∧
      (∀ ⦃t : ℝ⦄, 0 < t →
        Tendsto (fun n : ℕ ↦ deriv (halfLineSmoothApprox f φ n) t) atTop (𝓝 (deriv f t))) := by
  have hf_c1 : ContDiffOn ℝ 1 f (Ioi 0) := hf.contDiffOn_one_Ioi
  refine ⟨hf_c1,
    fun n ↦ contDiffOn_top_halfLineSmoothApprox hφ hf_c1.continuousOn n,
    fun n ↦ isOperatorMonotoneOn_halfLineSmoothApprox hφ hf n,
    fun _ ht ↦ tendsto_halfLineSmoothApprox hφ hf_c1.continuousOn ht,
    fun _ ht ↦ (tendsto_deriv_halfLineSmoothApprox hφ hf_c1 ht).2⟩

/-- **Global smooth approximation of positive operator monotone functions on `(0, ∞)`.**
Every positive operator monotone function `f` on `(0, ∞)` is differentiable on `(0, ∞)` and admits
a sequence `g : ℕ → ℝ → ℝ` of `C^∞` positive operator monotone functions on `(0, ∞)` such that
`g n t → f t` and `deriv (g n) t → deriv f t` as `n → ∞` for every `t > 0`. -/
theorem exists_contDiffOn_top_isOperatorMonotoneOn_Ioi_tendsto
    {f : ℝ → ℝ} (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f)
    (hf_pos : MapsTo f (Ioi 0) (Ioi 0)) :
    DifferentiableOn ℝ f (Ioi 0) ∧
      ∃ g : ℕ → ℝ → ℝ,
        (∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (g n) (Ioi 0)) ∧
        (∀ n, IsOperatorMonotoneOn.{u} (Ioi 0) (g n)) ∧
        (∀ n, MapsTo (g n) (Ioi 0) (Ioi 0)) ∧
        (∀ ⦃t : ℝ⦄, 0 < t → Tendsto (fun n ↦ g n t) atTop (𝓝 (f t))) ∧
        (∀ ⦃t : ℝ⦄, 0 < t → Tendsto (fun n ↦ deriv (g n) t) atTop (𝓝 (deriv f t))) := by
  have hφ : IsSmoothUnitMollifier standardMollifier := isSmoothUnitMollifier_standardMollifier
  obtain ⟨hf_c1, hsmooth, hmono, htend, hderiv⟩ :=
    tendsto_and_tendsto_deriv_halfLineSmoothApprox_of_isOperatorMonotoneOn hφ hf
  exact ⟨hf.differentiableOn_Ioi, halfLineSmoothApprox f standardMollifier,
    hsmooth, hmono, fun n ↦ mapsTo_Ioi_halfLineSmoothApprox hφ hf_c1.continuousOn hf_pos n,
    htend, hderiv⟩

/-- **Smooth operator monotone approximation on open subintervals `(a, b) ⊆ (0, ∞)`.**
Let `f` map `(0, ∞)` into `(0, ∞)` and be operator monotone on `(0, ∞)`, let `(a, b) ⊆ (0, ∞)`,
and let `S` be any finite subset of `(a, b)`. Then `f` is differentiable on `(0, ∞)` and there
exists a sequence `g : ℕ → ℝ → ℝ` of functions mapping `(0, ∞)` into `(0, ∞)` that are `C^∞` and
operator monotone on `(a, b)`, satisfy `g n t → f t` as `n → ∞` for all `t ∈ (a, b)`, and satisfy
`deriv (g n) t → deriv f t` as `n → ∞` for all `t ∈ S`. -/
theorem exists_contDiffOn_top_isOperatorMonotoneOn_tendsto
    {f : ℝ → ℝ} (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f)
    (hf_pos : MapsTo f (Ioi 0) (Ioi 0))
    {a b : ℝ} (hsub : Ioo a b ⊆ Ioi 0)
    {S : Finset ℝ} (hS : (S : Set ℝ) ⊆ Ioo a b) :
    DifferentiableOn ℝ f (Ioi 0) ∧
      ∃ g : ℕ → ℝ → ℝ,
        (∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (g n) (Ioo a b)) ∧
        (∀ n, IsOperatorMonotoneOn.{u} (Ioo a b) (g n)) ∧
        (∀ n, MapsTo (g n) (Ioi 0) (Ioi 0)) ∧
        (∀ t ∈ Ioo a b, Tendsto (fun n ↦ g n t) atTop (𝓝 (f t))) ∧
        (∀ t ∈ S, Tendsto (fun n ↦ deriv (g n) t) atTop (𝓝 (deriv f t))) := by
  obtain ⟨hdiff, g, hsmooth, hmono, hpos, htend, hderiv⟩ :=
    exists_contDiffOn_top_isOperatorMonotoneOn_Ioi_tendsto hf hf_pos
  exact ⟨hdiff, g,
    fun n ↦ (hsmooth n).mono hsub,
    fun n ↦ (hmono n).mono hsub,
    hpos,
    fun _ ht ↦ htend (hsub ht),
    fun _ ht ↦ hderiv (hsub (hS ht))⟩

end SmoothApproximationCorollary

end OperatorMonotone

end Papers.arxiv_2510_00121
