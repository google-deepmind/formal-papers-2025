module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos García Meixide, "Covariance as a
   commutator", arXiv:2508.09102, https://arxiv.org/abs/2508.09102. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_09102.DominatedEIC

/-!
# Functional Operators, Commutators, and Gradient-Algebra Corollaries

This module defines the functional statistical operators (`constRV`, `etaOp`, `expOp`, `mulOp`,
and the pathwise EIC operator `totalCenterOp`), establishes the Remark resolution `T(X) = T(PX)`
(`totalCenterOp_constRV_eq_etaOp_expOp`), and proves `def:comm`, `prop:cov`, `prop:prod-cent`,
`prop:cent-exp`, the Leibniz corollary (`L218`), and Corollary `cor:cov` (`L228`) in both settings:

1. Bounded measurable observables on the nonparametric model `probMeasureModel 𝒳`.
2. General $L^4(P)$ (and $L^2(P)$) observables on `dominatedBoundedModel P`.

See `Papers/arxiv_2508_09102/JacobiIdentity.lean` for `lem:pieces`, `thm:jacobi`, and
non-vacuity witnesses.

## Main declarations

- `Papers.arxiv_2508_09102.constRV`, `etaOp`, `expOp`, `mulOp`, `totalCenterOp`
- `Papers.arxiv_2508_09102.totalCenterOp_etaOp`, `totalCenterOp_constRV_eq_etaOp_expOp`
- `Papers.arxiv_2508_09102.commExpMul`, `commMulCenterFun`, `commMulCenterLp`, `commCenterExp`
- `Papers.arxiv_2508_09102.prop_cov_functional`, `prop_prod_cent_probMeasureModel`,
  `prop_prod_cent_dominated`, `prop_cent_exp_probMeasureModel`, `prop_cent_exp_dominated`
- `Papers.arxiv_2508_09102.cor_leibniz_probMeasureModel`, `cor_leibniz_dominated`,
  `cor_cov_probMeasureModel`, `cor_cov_dominated`,
  `totalCenterOp_cov_eq_sub_probMeasureModel`, `totalCenterOp_cov_eq_sub_dominated`

## Source correspondence

Source: `arxiv.tex` (`arXiv:2508.09102`).

- Remark (`T(X) = T(PX)`, L127) and `PT = 0` (L173): `totalCenterOp_constRV_eq_etaOp_expOp`,
  `expFunctional_totalCenterOp_eq_zero`.
- Example "Variance" (`L150` quotient invariance):
  `scalarCanonicalGradient_centered_sq_mean_eq_var_dominated`.
- `\label{def:comm}`: `commExpMul`, `commMulCenterFun`, `commMulCenterLp`, `commCenterExp`.
- `\label{prop:cov}`: `prop_cov_functional`.
- `\label{prop:prod-cent}`: `prop_prod_cent_probMeasureModel`, `prop_prod_cent_dominated`.
- `\label{prop:cent-exp}`: `prop_cent_exp_probMeasureModel`, `prop_cent_exp_dominated`.
- Corollary (`L218–L225`): `cor_leibniz_probMeasureModel`, `cor_leibniz_dominated`.
- Corollary `\label{cor:cov}` (`L228–L236`): `cor_cov_probMeasureModel`, `cor_cov_dominated`,
  `totalCenterOp_cov_eq_sub_probMeasureModel`, `totalCenterOp_cov_eq_sub_dominated`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace ProbabilityTheory Topology

namespace Papers.arxiv_2508_09102

section FunctionalOperators

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Embeds a fixed observable $X : \mathcal{X} \to \mathbb{R}$ as a $Q$-independent observable
functional `Measure 𝒳 → 𝒳 → ℝ`. -/
@[expose] def constRV (X : 𝒳 → ℝ) : Measure 𝒳 → 𝒳 → ℝ :=
  fun _ x ↦ X x

/-- Definitional unfolding of `constRV`. -/
lemma constRV_def (X : 𝒳 → ℝ) : constRV X = fun _ x ↦ X x :=
  rfl

/-- Pointwise evaluation of `constRV`. -/
@[simp]
theorem constRV_apply (X : 𝒳 → ℝ) (Q : Measure 𝒳) (x : 𝒳) : constRV X Q x = X x :=
  rfl

/-- Embeds a scalar statistical functional $\psi : \mathrm{Measure}\,\mathcal{X} \to \mathbb{R}$
as a spatially constant observable functional `Measure 𝒳 → 𝒳 → ℝ`. -/
@[expose] def etaOp (ψ : Measure 𝒳 → ℝ) : Measure 𝒳 → 𝒳 → ℝ :=
  fun Q _ ↦ ψ Q

/-- Definitional unfolding of `etaOp`. -/
lemma etaOp_def (ψ : Measure 𝒳 → ℝ) : etaOp ψ = fun Q _ ↦ ψ Q :=
  rfl

/-- Pointwise evaluation of `etaOp`. -/
@[simp]
theorem etaOp_apply (ψ : Measure 𝒳 → ℝ) (Q : Measure 𝒳) (x : 𝒳) : etaOp ψ Q x = ψ Q :=
  rfl

/-- The expectation operator $P$ acting on observable functionals:
$Q \mapsto \int F(Q, x)\,\mathrm{d}Q(x)$. -/
@[expose] noncomputable def expOp (F : Measure 𝒳 → 𝒳 → ℝ) : Measure 𝒳 → ℝ :=
  fun Q ↦ ∫ x, F Q x ∂Q

/-- Definitional unfolding of `expOp`. -/
lemma expOp_def (F : Measure 𝒳 → 𝒳 → ℝ) : expOp F = fun Q ↦ ∫ x, F Q x ∂Q :=
  rfl

/-- Evaluation of `expOp`. -/
@[simp]
theorem expOp_apply (F : Measure 𝒳 → 𝒳 → ℝ) (Q : Measure 𝒳) : expOp F Q = ∫ x, F Q x ∂Q :=
  rfl

/-- Pointwise multiplication $\otimes$ on observable functionals. -/
@[expose] def mulOp (F G : Measure 𝒳 → 𝒳 → ℝ) : Measure 𝒳 → 𝒳 → ℝ :=
  fun Q x ↦ F Q x * G Q x

/-- Definitional unfolding of `mulOp`. -/
lemma mulOp_def (F G : Measure 𝒳 → 𝒳 → ℝ) : mulOp F G = fun Q x ↦ F Q x * G Q x :=
  rfl

/-- Pointwise evaluation of `mulOp`. -/
@[simp]
theorem mulOp_apply (F G : Measure 𝒳 → 𝒳 → ℝ) (Q : Measure 𝒳) (x : 𝒳) :
    mulOp F G Q x = F Q x * G Q x :=
  rfl

/-- On any probability measure $Q$, `expOp` is a left inverse to `etaOp`: $P(\eta(\psi)) = \psi$. -/
theorem expOp_etaOp (ψ : Measure 𝒳 → ℝ) (Q : Measure 𝒳) [IsProbabilityMeasure Q] :
    expOp (etaOp ψ) Q = ψ Q := by
  simp [expOp_apply, etaOp_apply, probReal_univ]

/-- Repaired centering / EIC operator $T$ on observable functionals relative to model $M$ at $P$,
defined as the scalar canonical gradient of $Q \mapsto \mathbb{E}_Q[F(Q)]$. -/
@[expose] noncomputable def totalCenterOp (M : Set (Measure 𝒳)) (P : Measure 𝒳)
    [IsProbabilityMeasure P] (F : Measure 𝒳 → 𝒳 → ℝ) : Lp ℝ 2 P :=
  scalarCanonicalGradient M (expOp F) P

/-- Definitional unfolding of `totalCenterOp`. -/
lemma totalCenterOp_def (M : Set (Measure 𝒳)) (P : Measure 𝒳) [IsProbabilityMeasure P]
    (F : Measure 𝒳 → 𝒳 → ℝ) :
    totalCenterOp M P F = scalarCanonicalGradient M (expOp F) P :=
  rfl

/-- Mean-zero property $P \circ T = 0$ (`arxiv.tex:173`) for `totalCenterOp`. -/
theorem expFunctional_totalCenterOp_eq_zero (M : Set (Measure 𝒳)) (P : Measure 𝒳)
    [IsProbabilityMeasure P] (F : Measure 𝒳 → 𝒳 → ℝ) :
    expFunctional P (totalCenterOp M P F) = 0 :=
  expFunctional_scalarCanonicalGradient M (expOp F) P

private lemma scalarCanonicalGradient_congr_of_model {M : Set (Measure 𝒳)} {P : Measure 𝒳}
    [IsProbabilityMeasure P] {ψ₁ ψ₂ : Measure 𝒳 → ℝ}
    (h_iff : ∀ P_path s, HasModelDQMScoreAt M P_path P s →
      ψ₁ P = ψ₂ P ∧ ∀ᶠ t in 𝓝[≠] (0 : ℝ), ψ₁ (P_path t) = ψ₂ (P_path t)) :
    scalarCanonicalGradient M ψ₁ P = scalarCanonicalGradient M ψ₂ P := by
  classical
  have hderiv : ∀ d : semiparametricTangentSpace M P →L[ℝ] EuclideanSpace ℝ (Fin 1),
      HasPathwiseDerivativeAt M (scalarFun1 ψ₁) P d ↔
        HasPathwiseDerivativeAt M (scalarFun1 ψ₂) P d := by
    intro d
    constructor <;> intro h P_path s hs
    · obtain ⟨hP, ht⟩ := h_iff P_path s hs
      refine (h P_path s hs).congr' ?_
      filter_upwards [ht] with t hqt
      ext i
      simp [scalarFun1_apply, hqt, hP]
    · obtain ⟨hP, ht⟩ := h_iff P_path s hs
      refine (h P_path s hs).congr' ?_
      filter_upwards [ht] with t hqt
      ext i
      simp [scalarFun1_apply, hqt, hP]
  have hcan : ∀ D : Fin 1 → Lp ℝ 2 P,
      IsCanonicalGradientAt M (scalarFun1 ψ₁) P D ↔
        IsCanonicalGradientAt M (scalarFun1 ψ₂) P D := fun D ↦
    ⟨fun ⟨ht, hd⟩ ↦ ⟨ht, (hderiv _).mp hd⟩, fun ⟨ht, hd⟩ ↦ ⟨ht, (hderiv _).mpr hd⟩⟩
  have hdiff : IsPathwiseDifferentiableAt M (scalarFun1 ψ₁) P ↔
      IsPathwiseDifferentiableAt M (scalarFun1 ψ₂) P := by
    constructor <;> rintro ⟨d, hd⟩
    · exact ((hderiv d).mp hd).isPathwiseDifferentiableAt
    · exact ((hderiv d).mpr hd).isPathwiseDifferentiableAt
  by_cases h₂ : IsPathwiseDifferentiableAt M (scalarFun1 ψ₂) P
  · have h₁ : IsPathwiseDifferentiableAt M (scalarFun1 ψ₁) P := hdiff.mpr h₂
    have hcanon₂ := h₂.isCanonicalGradientAt_canonicalGradient
    have hcanon₁ := (hcan _).mpr hcanon₂
    rw [scalarCanonicalGradient_def, scalarCanonicalGradient_def]
    exact congrFun hcanon₁.eq_canonicalGradient.symm 0
  · have h₁ : ¬ IsPathwiseDifferentiableAt M (scalarFun1 ψ₁) P := fun h ↦ h₂ (hdiff.mp h)
    rw [scalarCanonicalGradient_def, scalarCanonicalGradient_def, canonicalGradient_def,
      canonicalGradient_def, dite_eq_right h₁, dite_eq_right h₂]

/-- Applying `totalCenterOp` to an embedded statistical functional `etaOp ψ` yields
`scalarCanonicalGradient M ψ P`. -/
@[simp]
theorem totalCenterOp_etaOp (M : Set (Measure 𝒳)) (P : Measure 𝒳) [IsProbabilityMeasure P]
    (ψ : Measure 𝒳 → ℝ) :
    totalCenterOp M P (etaOp ψ) = scalarCanonicalGradient M ψ P := by
  rw [totalCenterOp_def]
  refine scalarCanonicalGradient_congr_of_model fun P_path s hs ↦ ?_
  refine ⟨expOp_etaOp ψ P, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hs.2.2.1] with t ht_prob
  have : IsProbabilityMeasure (P_path t) := ht_prob
  exact expOp_etaOp ψ (P_path t)

/-- Congruence of `totalCenterOp M P (etaOp ·)` when two functionals agree on `M` and at `P`. -/
theorem totalCenterOp_etaOp_congr {M : Set (Measure 𝒳)} {P : Measure 𝒳}
    [IsProbabilityMeasure P] {ψ₁ ψ₂ : Measure 𝒳 → ℝ}
    (h_eq : ∀ Q ∈ M, ψ₁ Q = ψ₂ Q) (hP : ψ₁ P = ψ₂ P) :
    totalCenterOp M P (etaOp ψ₁) = totalCenterOp M P (etaOp ψ₂) := by
  rw [totalCenterOp_etaOp, totalCenterOp_etaOp]
  refine scalarCanonicalGradient_congr_of_model fun P_path s hs ↦ ?_
  refine ⟨hP, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hs.1] with t ht
  exact h_eq (P_path t) ht

/-- Resolution of the Remark identity $T(X) = T(PX)$ (`arxiv.tex:127`) under `totalCenterOp`:
both sides differentiate $Q \mapsto \mathbb{E}_Q[X]$. -/
theorem totalCenterOp_constRV_eq_etaOp_expOp (M : Set (Measure 𝒳)) (P : Measure 𝒳)
    [IsProbabilityMeasure P] (X : 𝒳 → ℝ) :
    totalCenterOp M P (constRV X) = totalCenterOp M P (etaOp (expOp (constRV X))) := by
  rw [totalCenterOp_etaOp, totalCenterOp_def]

/-- On `probMeasureModel 𝒳`, `totalCenterOp` on a bounded measurable observable `constRV X`
equals `centerOp P (hX_memLp.toLp X)`. -/
theorem totalCenterOp_constRV_probMeasureModel {P : Measure 𝒳} [IsProbabilityMeasure P]
    {X : 𝒳 → ℝ} (hX_meas : Measurable X) (hX_bdd : ∃ C : ℝ, ∀ x, |X x| ≤ C)
    (hX_memLp : MemLp X 2 P := memLp_of_bounded_measurable hX_meas hX_bdd 2) :
    totalCenterOp (probMeasureModel 𝒳) P (constRV X) = centerOp P (hX_memLp.toLp X) :=
  scalarCanonicalGradient_mean_probMeasureModel hX_meas hX_bdd hX_memLp

/-- On `dominatedBoundedModel P`, `totalCenterOp` on any `X ∈ L^2(P)` equals
`centerOp P (hX.toLp X)`. -/
theorem totalCenterOp_constRV_dominated {P : Measure 𝒳} [IsProbabilityMeasure P]
    {X : 𝒳 → ℝ} (hX : MemLp X 2 P) :
    totalCenterOp (dominatedBoundedModel P) P (constRV X) = centerOp P (hX.toLp X) :=
  scalarCanonicalGradient_mean_dominated hX

/-- Quotient invariance from Example "Variance" (`arxiv.tex:150`) on `dominatedBoundedModel P`:
with $\mu_X = P(X)$ fixed, $T(P((X - \mu_X)^2)) = T(\mathrm{Var}_P(X))$. -/
theorem scalarCanonicalGradient_centered_sq_mean_eq_var_dominated {P : Measure 𝒳}
    [IsProbabilityMeasure P] {X : 𝒳 → ℝ} (hX4 : MemLp X 4 P) :
    totalCenterOp (dominatedBoundedModel P) P
        (etaOp (fun Q ↦ ∫ x, (X x - ∫ y, X y ∂P) ^ 2 ∂Q)) =
      totalCenterOp (dominatedBoundedModel P) P (etaOp (fun Q ↦ Var[X; Q])) := by
  rw [totalCenterOp_etaOp, totalCenterOp_etaOp]
  have hX2 : MemLp X 2 P := hX4.mono_exponent (by norm_num)
  have hc : MemLp (fun x ↦ X x - ∫ y, X y ∂P) 4 P :=
    memLp_center_four_of_four hX4 (∫ y, X y ∂P)
  have hsq : MemLp (fun x ↦ (X x - ∫ y, X y ∂P) ^ 2) 2 P :=
    (memLp_mul_two_of_four hc hc).ae_eq (Eventually.of_forall fun x ↦ (sq _).symm)
  rw [scalarCanonicalGradient_mean_dominated hsq]
  refine Lp.ext ?_
  have hvar := (scalarCanonicalGradient_var_dominated hX4).2
  filter_upwards [centerOp_ae_eq P (hsq.toLp _), hvar, hsq.coeFn_toLp] with x hc_ae hv hx_sq
  have h_int : expFunctional P (hsq.toLp (fun x ↦ (X x - ∫ y, X y ∂P) ^ 2)) = Var[X; P] := by
    rw [expFunctional_apply, integral_congr_ae hsq.coeFn_toLp,
      variance_eq_integral hX2.aestronglyMeasurable.aemeasurable]
  rw [hc_ae, hx_sq, h_int, hv]

end FunctionalOperators

section RepairedCommutators

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

omit [MeasurableSpace 𝒳] in
private lemma bdd_mul {X Y : 𝒳 → ℝ}
    (hX : ∃ C : ℝ, ∀ x, |X x| ≤ C) (hY : ∃ C : ℝ, ∀ x, |Y x| ≤ C) :
    ∃ CXY : ℝ, ∀ x, |X x * Y x| ≤ CXY := by
  obtain ⟨CX, hCX⟩ := hX
  obtain ⟨CY, hCY⟩ := hY
  exact ⟨CX * CY, fun x ↦ by
    rw [abs_mul]
    exact mul_le_mul (hCX x) (hCY x) (abs_nonneg _) (le_trans (abs_nonneg _) (hCX x))⟩

private lemma expFunctional_toLp {P : Measure 𝒳} [IsProbabilityMeasure P] {f : 𝒳 → ℝ}
    (hf : MemLp f 2 P) : expFunctional P (hf.toLp f) = ∫ y, f y ∂P := by
  rw [expFunctional_apply]
  exact integral_congr_ae hf.coeFn_toLp

/-- Square-integrability of the product of `totalCenterOp`-centered bounded observables on
`probMeasureModel 𝒳`. -/
theorem memLp_totalCenterOp_constRV_mul_probMeasureModel {P : Measure 𝒳}
    [IsProbabilityMeasure P] {X Y : 𝒳 → ℝ}
    (hX_meas : Measurable X) (hX_bdd : ∃ C : ℝ, ∀ x, |X x| ≤ C)
    (hY_meas : Measurable Y) (hY_bdd : ∃ C : ℝ, ∀ x, |Y x| ≤ C) :
    MemLp (fun x ↦
      (totalCenterOp (probMeasureModel 𝒳) P (constRV X)) x *
      (totalCenterOp (probMeasureModel 𝒳) P (constRV Y)) x) 2 P := by
  have hX2 : MemLp X 2 P := memLp_of_bounded_measurable hX_meas hX_bdd 2
  have hY2 : MemLp Y 2 P := memLp_of_bounded_measurable hY_meas hY_bdd 2
  rw [totalCenterOp_constRV_probMeasureModel hX_meas hX_bdd hX2,
    totalCenterOp_constRV_probMeasureModel hY_meas hY_bdd hY2]
  exact memLp_center_mul_two_of_four
    ((memLp_of_bounded_measurable hX_meas hX_bdd 4).ae_eq hX2.coeFn_toLp.symm)
    ((memLp_of_bounded_measurable hY_meas hY_bdd 4).ae_eq hY2.coeFn_toLp.symm)

/-- Square-integrability of `(totalCenterOp (probMeasureModel 𝒳) P (etaOp (expOp (constRV X))))`
times `(totalCenterOp (probMeasureModel 𝒳) P (etaOp (expOp (constRV Y))))`. -/
theorem memLp_totalCenterOp_etaOp_expOp_mul_probMeasureModel {P : Measure 𝒳}
    [IsProbabilityMeasure P] {X Y : 𝒳 → ℝ}
    (hX_meas : Measurable X) (hX_bdd : ∃ C : ℝ, ∀ x, |X x| ≤ C)
    (hY_meas : Measurable Y) (hY_bdd : ∃ C : ℝ, ∀ x, |Y x| ≤ C) :
    MemLp (fun x ↦
      (totalCenterOp (probMeasureModel 𝒳) P (etaOp (expOp (constRV X)))) x *
      (totalCenterOp (probMeasureModel 𝒳) P (etaOp (expOp (constRV Y)))) x) 2 P := by
  rw [← totalCenterOp_constRV_eq_etaOp_expOp, ← totalCenterOp_constRV_eq_etaOp_expOp]
  exact memLp_totalCenterOp_constRV_mul_probMeasureModel hX_meas hX_bdd hY_meas hY_bdd

/-- Square-integrability of the product of `totalCenterOp`-centered $L^4(P)$ observables on
`dominatedBoundedModel P`. -/
theorem memLp_totalCenterOp_constRV_mul_dominated {P : Measure 𝒳}
    [IsProbabilityMeasure P] {X Y : 𝒳 → ℝ} (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P) :
    MemLp (fun x ↦
      (totalCenterOp (dominatedBoundedModel P) P (constRV X)) x *
      (totalCenterOp (dominatedBoundedModel P) P (constRV Y)) x) 2 P := by
  have hX2 : MemLp X 2 P := hX4.mono_exponent (by norm_num)
  have hY2 : MemLp Y 2 P := hY4.mono_exponent (by norm_num)
  rw [totalCenterOp_constRV_dominated hX2, totalCenterOp_constRV_dominated hY2]
  exact memLp_center_mul_two_of_four
    (hX4.ae_eq hX2.coeFn_toLp.symm) (hY4.ae_eq hY2.coeFn_toLp.symm)

/-- Square-integrability of
`(totalCenterOp (dominatedBoundedModel P) P (etaOp (expOp (constRV X))))` times
`(totalCenterOp (dominatedBoundedModel P) P (etaOp (expOp (constRV Y))))`. -/
theorem memLp_totalCenterOp_etaOp_expOp_mul_dominated {P : Measure 𝒳}
    [IsProbabilityMeasure P] {X Y : 𝒳 → ℝ} (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P) :
    MemLp (fun x ↦
      (totalCenterOp (dominatedBoundedModel P) P (etaOp (expOp (constRV X)))) x *
      (totalCenterOp (dominatedBoundedModel P) P (etaOp (expOp (constRV Y)))) x) 2 P := by
  rw [← totalCenterOp_constRV_eq_etaOp_expOp, ← totalCenterOp_constRV_eq_etaOp_expOp]
  exact memLp_totalCenterOp_constRV_mul_dominated hX4 hY4

/-- Functional expectation--multiplication commutator $[P, \otimes](F, G) := P(FG) - (PF)(PG)$
(`def:comm`, `arxiv.tex:167`). -/
@[expose] noncomputable def commExpMul (Q : Measure 𝒳) (F G : Measure 𝒳 → 𝒳 → ℝ) : ℝ :=
  expOp (mulOp F G) Q - expOp F Q * expOp G Q

/-- Definitional unfolding of `commExpMul`. -/
lemma commExpMul_def (Q : Measure 𝒳) (F G : Measure 𝒳 → 𝒳 → ℝ) :
    commExpMul Q F G = expOp (mulOp F G) Q - expOp F Q * expOp G Q :=
  rfl

/-- Functional product--centering commutator $[\otimes, T](F, G) := (TF)(TG) - T(FG)$ evaluated
pointwise (`def:comm`, `arxiv.tex:168`). -/
@[expose] noncomputable def commMulCenterFun (M : Set (Measure 𝒳)) (P : Measure 𝒳)
    [IsProbabilityMeasure P] (F G : Measure 𝒳 → 𝒳 → ℝ) : 𝒳 → ℝ :=
  fun x ↦ (totalCenterOp M P F) x * (totalCenterOp M P G) x - (totalCenterOp M P (mulOp F G)) x

/-- Definitional unfolding of `commMulCenterFun`. -/
lemma commMulCenterFun_def (M : Set (Measure 𝒳)) (P : Measure 𝒳) [IsProbabilityMeasure P]
    (F G : Measure 𝒳 → 𝒳 → ℝ) :
    commMulCenterFun M P F G = fun x ↦
      (totalCenterOp M P F) x * (totalCenterOp M P G) x - (totalCenterOp M P (mulOp F G)) x :=
  rfl

/-- $L^2(P)$ element representing $[\otimes, T](F, G)$ when $(TF)(TG) \in L^2(P)$. -/
@[expose] noncomputable def commMulCenterLp (M : Set (Measure 𝒳)) (P : Measure 𝒳)
    [IsProbabilityMeasure P] (F G : Measure 𝒳 → 𝒳 → ℝ)
    (hFG : MemLp (fun x ↦ (totalCenterOp M P F) x * (totalCenterOp M P G) x) 2 P) :
    Lp ℝ 2 P :=
  mulLp2 P hFG - totalCenterOp M P (mulOp F G)

/-- Definitional unfolding of `commMulCenterLp`. -/
lemma commMulCenterLp_def (M : Set (Measure 𝒳)) (P : Measure 𝒳) [IsProbabilityMeasure P]
    (F G : Measure 𝒳 → 𝒳 → ℝ)
    (hFG : MemLp (fun x ↦ (totalCenterOp M P F) x * (totalCenterOp M P G) x) 2 P) :
    commMulCenterLp M P F G hFG = mulLp2 P hFG - totalCenterOp M P (mulOp F G) :=
  rfl

/-- Functional centering--expectation commutator $[T, P](F, G) := (T(PF), T(PG))$
(`def:comm`, `arxiv.tex:169`). -/
@[expose] noncomputable def commCenterExp (M : Set (Measure 𝒳)) (P : Measure 𝒳)
    [IsProbabilityMeasure P] (F G : Measure 𝒳 → 𝒳 → ℝ) : Lp ℝ 2 P × Lp ℝ 2 P :=
  (totalCenterOp M P (etaOp (expOp F)), totalCenterOp M P (etaOp (expOp G)))

/-- Definitional unfolding of `commCenterExp`. -/
lemma commCenterExp_def (M : Set (Measure 𝒳)) (P : Measure 𝒳) [IsProbabilityMeasure P]
    (F G : Measure 𝒳 → 𝒳 → ℝ) :
    commCenterExp M P F G =
      (totalCenterOp M P (etaOp (expOp F)), totalCenterOp M P (etaOp (expOp G))) :=
  rfl

/-- Proposition `prop:cov` (`arxiv.tex:176-186`) on `constRV`: for all $X, Y \in L^2(P)$,
$[P, \otimes](X, Y) = P(XY) - (PX)(PY) = \mathrm{Cov}_P(X, Y)$. -/
theorem prop_cov_functional {P : Measure 𝒳} [IsProbabilityMeasure P]
    {X Y : 𝒳 → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    commExpMul P (constRV X) (constRV Y) = cov[X, Y; P] := by
  rw [commExpMul_def, expOp_apply, expOp_apply, expOp_apply]
  exact (covariance_eq_sub hX hY).symm

/-- Proposition `prop:prod-cent` (`arxiv.tex:190-200`) on `probMeasureModel 𝒳` for bounded
measurable variables $X, Y$. -/
theorem prop_prod_cent_probMeasureModel {P : Measure 𝒳} [IsProbabilityMeasure P]
    {X Y : 𝒳 → ℝ} (hX_meas : Measurable X) (hX_bdd : ∃ C : ℝ, ∀ x, |X x| ≤ C)
    (hY_meas : Measurable Y) (hY_bdd : ∃ C : ℝ, ∀ x, |Y x| ≤ C)
    (hX_memLp : MemLp X 2 P := memLp_of_bounded_measurable hX_meas hX_bdd 2)
    (hY_memLp : MemLp Y 2 P := memLp_of_bounded_measurable hY_meas hY_bdd 2)
    (hT : MemLp (fun x ↦ (totalCenterOp (probMeasureModel 𝒳) P (constRV X)) x *
      (totalCenterOp (probMeasureModel 𝒳) P (constRV Y)) x) 2 P :=
      memLp_totalCenterOp_constRV_mul_probMeasureModel hX_meas hX_bdd hY_meas hY_bdd) :
    (commMulCenterLp (probMeasureModel 𝒳) P (constRV X) (constRV Y) hT : 𝒳 → ℝ) =ᵐ[P]
      fun x ↦ (X x - ∫ y, X y ∂P) * (Y x - ∫ y, Y y ∂P) -
        (X x * Y x - ∫ y, X y * Y y ∂P) := by
  have hXY_bdd := bdd_mul hX_bdd hY_bdd
  have hXY_memLp : MemLp (fun x ↦ X x * Y x) 2 P :=
    memLp_mul_of_bounded_measurable hX_meas hX_bdd hY_meas hY_bdd 2
  have hTX := totalCenterOp_constRV_probMeasureModel hX_meas hX_bdd hX_memLp
  have hTY := totalCenterOp_constRV_probMeasureModel hY_meas hY_bdd hY_memLp
  have hTXY : totalCenterOp (probMeasureModel 𝒳) P (mulOp (constRV X) (constRV Y)) =
      centerOp P (hXY_memLp.toLp (fun x ↦ X x * Y x)) :=
    scalarCanonicalGradient_mean_probMeasureModel (hX_meas.mul hY_meas) hXY_bdd hXY_memLp
  have h_sub := Lp.coeFn_sub (mulLp2 P hT)
    (totalCenterOp (probMeasureModel 𝒳) P (mulOp (constRV X) (constRV Y)))
  filter_upwards [h_sub, mulLp2_ae_eq P hT, centerOp_ae_eq P (hX_memLp.toLp X),
    centerOp_ae_eq P (hY_memLp.toLp Y), centerOp_ae_eq P (hXY_memLp.toLp (fun x ↦ X x * Y x)),
    hX_memLp.coeFn_toLp, hY_memLp.coeFn_toLp, hXY_memLp.coeFn_toLp]
    with x hsx hm hcx hcy hcxy hxx hyy hxyy
  rw [commMulCenterLp_def, hsx, Pi.sub_apply, hm, hTX, hTY, hTXY, hcx, hcy, hcxy, hxx, hyy, hxyy,
    expFunctional_toLp hX_memLp, expFunctional_toLp hY_memLp, expFunctional_toLp hXY_memLp]

/-- Proposition `prop:prod-cent` (`arxiv.tex:190-200`) on `dominatedBoundedModel P` for any
$X, Y \in L^4(P)$. -/
theorem prop_prod_cent_dominated {P : Measure 𝒳} [IsProbabilityMeasure P]
    {X Y : 𝒳 → ℝ} (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P)
    (hT : MemLp (fun x ↦ (totalCenterOp (dominatedBoundedModel P) P (constRV X)) x *
      (totalCenterOp (dominatedBoundedModel P) P (constRV Y)) x) 2 P :=
      memLp_totalCenterOp_constRV_mul_dominated hX4 hY4) :
    (commMulCenterLp (dominatedBoundedModel P) P (constRV X) (constRV Y) hT : 𝒳 → ℝ) =ᵐ[P]
      fun x ↦ (X x - ∫ y, X y ∂P) * (Y x - ∫ y, Y y ∂P) -
        (X x * Y x - ∫ y, X y * Y y ∂P) := by
  have hX2 : MemLp X 2 P := hX4.mono_exponent (by norm_num)
  have hY2 : MemLp Y 2 P := hY4.mono_exponent (by norm_num)
  have hXY2 : MemLp (fun x ↦ X x * Y x) 2 P := memLp_mul_two_of_four hX4 hY4
  have hTX := totalCenterOp_constRV_dominated hX2
  have hTY := totalCenterOp_constRV_dominated hY2
  have hTXY : totalCenterOp (dominatedBoundedModel P) P (mulOp (constRV X) (constRV Y)) =
      centerOp P (hXY2.toLp (fun x ↦ X x * Y x)) :=
    scalarCanonicalGradient_mean_dominated hXY2
  have h_sub := Lp.coeFn_sub (mulLp2 P hT)
    (totalCenterOp (dominatedBoundedModel P) P (mulOp (constRV X) (constRV Y)))
  filter_upwards [h_sub, mulLp2_ae_eq P hT, centerOp_ae_eq P (hX2.toLp X),
    centerOp_ae_eq P (hY2.toLp Y), centerOp_ae_eq P (hXY2.toLp (fun x ↦ X x * Y x)),
    hX2.coeFn_toLp, hY2.coeFn_toLp, hXY2.coeFn_toLp]
    with x hsx hm hcx hcy hcxy hxx hyy hxyy
  rw [commMulCenterLp_def, hsx, Pi.sub_apply, hm, hTX, hTY, hTXY, hcx, hcy, hcxy, hxx, hyy, hxyy,
    expFunctional_toLp hX2, expFunctional_toLp hY2, expFunctional_toLp hXY2]

/-- Proposition `prop:cent-exp` (`arxiv.tex:203-213`) on `probMeasureModel 𝒳` for bounded
measurable variables $X, Y$: $[T, P](X, Y) = (T(PX), T(PY)) = (X - \mu_X, Y - \mu_Y)$. -/
theorem prop_cent_exp_probMeasureModel {P : Measure 𝒳} [IsProbabilityMeasure P]
    {X Y : 𝒳 → ℝ} (hX_meas : Measurable X) (hX_bdd : ∃ C : ℝ, ∀ x, |X x| ≤ C)
    (hY_meas : Measurable Y) (hY_bdd : ∃ C : ℝ, ∀ x, |Y x| ≤ C)
    (hX_memLp : MemLp X 2 P := memLp_of_bounded_measurable hX_meas hX_bdd 2)
    (hY_memLp : MemLp Y 2 P := memLp_of_bounded_measurable hY_meas hY_bdd 2) :
    commCenterExp (probMeasureModel 𝒳) P (constRV X) (constRV Y) =
      (centerOp P (hX_memLp.toLp X), centerOp P (hY_memLp.toLp Y)) ∧
    ((commCenterExp (probMeasureModel 𝒳) P (constRV X) (constRV Y)).1 : 𝒳 → ℝ) =ᵐ[P]
      (fun x ↦ X x - ∫ y, X y ∂P) ∧
    ((commCenterExp (probMeasureModel 𝒳) P (constRV X) (constRV Y)).2 : 𝒳 → ℝ) =ᵐ[P]
      (fun x ↦ Y x - ∫ y, Y y ∂P) := by
  have h1 : totalCenterOp (probMeasureModel 𝒳) P (etaOp (expOp (constRV X))) =
      centerOp P (hX_memLp.toLp X) := by
    rw [← totalCenterOp_constRV_eq_etaOp_expOp]
    exact totalCenterOp_constRV_probMeasureModel hX_meas hX_bdd hX_memLp
  have h2 : totalCenterOp (probMeasureModel 𝒳) P (etaOp (expOp (constRV Y))) =
      centerOp P (hY_memLp.toLp Y) := by
    rw [← totalCenterOp_constRV_eq_etaOp_expOp]
    exact totalCenterOp_constRV_probMeasureModel hY_meas hY_bdd hY_memLp
  have hpair : commCenterExp (probMeasureModel 𝒳) P (constRV X) (constRV Y) =
      (centerOp P (hX_memLp.toLp X), centerOp P (hY_memLp.toLp Y)) :=
    Prod.ext h1 h2
  refine ⟨hpair, ?_, ?_⟩
  · filter_upwards [centerOp_ae_eq P (hX_memLp.toLp X), hX_memLp.coeFn_toLp] with x hc hx
    rw [hpair, hc, hx, expFunctional_toLp hX_memLp]
  · filter_upwards [centerOp_ae_eq P (hY_memLp.toLp Y), hY_memLp.coeFn_toLp] with x hc hx
    rw [hpair, hc, hx, expFunctional_toLp hY_memLp]

/-- Proposition `prop:cent-exp` (`arxiv.tex:203-213`) on `dominatedBoundedModel P` for any
$X, Y \in L^2(P)$: $[T, P](X, Y) = (T(PX), T(PY)) = (X - \mu_X, Y - \mu_Y)$. -/
theorem prop_cent_exp_dominated {P : Measure 𝒳} [IsProbabilityMeasure P]
    {X Y : 𝒳 → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    commCenterExp (dominatedBoundedModel P) P (constRV X) (constRV Y) =
      (centerOp P (hX.toLp X), centerOp P (hY.toLp Y)) ∧
    ((commCenterExp (dominatedBoundedModel P) P (constRV X) (constRV Y)).1 : 𝒳 → ℝ) =ᵐ[P]
      (fun x ↦ X x - ∫ y, X y ∂P) ∧
    ((commCenterExp (dominatedBoundedModel P) P (constRV X) (constRV Y)).2 : 𝒳 → ℝ) =ᵐ[P]
      (fun x ↦ Y x - ∫ y, Y y ∂P) := by
  have h1 : totalCenterOp (dominatedBoundedModel P) P (etaOp (expOp (constRV X))) =
      centerOp P (hX.toLp X) := by
    rw [← totalCenterOp_constRV_eq_etaOp_expOp]
    exact totalCenterOp_constRV_dominated hX
  have h2 : totalCenterOp (dominatedBoundedModel P) P (etaOp (expOp (constRV Y))) =
      centerOp P (hY.toLp Y) := by
    rw [← totalCenterOp_constRV_eq_etaOp_expOp]
    exact totalCenterOp_constRV_dominated hY
  have hpair : commCenterExp (dominatedBoundedModel P) P (constRV X) (constRV Y) =
      (centerOp P (hX.toLp X), centerOp P (hY.toLp Y)) :=
    Prod.ext h1 h2
  refine ⟨hpair, ?_, ?_⟩
  · filter_upwards [centerOp_ae_eq P (hX.toLp X), hX.coeFn_toLp] with x hc hx
    rw [hpair, hc, hx, expFunctional_toLp hX]
  · filter_upwards [centerOp_ae_eq P (hY.toLp Y), hY.coeFn_toLp] with x hc hx
    rw [hpair, hc, hx, expFunctional_toLp hY]

end RepairedCommutators

section Corollaries

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Corollary (`arxiv.tex:218-225`) on `probMeasureModel 𝒳`:
$T(PX) T(PY) + T(PX \cdot PY) = T(P(XY)) + \mathrm{Cov}_P(X, Y)$ in $L^2(P)$. -/
theorem cor_leibniz_probMeasureModel {P : Measure 𝒳} [IsProbabilityMeasure P]
    {X Y : 𝒳 → ℝ} (hX_meas : Measurable X) (hX_bdd : ∃ C : ℝ, ∀ x, |X x| ≤ C)
    (hY_meas : Measurable Y) (hY_bdd : ∃ C : ℝ, ∀ x, |Y x| ≤ C)
    (hTP : MemLp (fun x ↦
      (totalCenterOp (probMeasureModel 𝒳) P (etaOp (expOp (constRV X)))) x *
      (totalCenterOp (probMeasureModel 𝒳) P (etaOp (expOp (constRV Y)))) x) 2 P :=
      memLp_totalCenterOp_etaOp_expOp_mul_probMeasureModel hX_meas hX_bdd hY_meas hY_bdd) :
    mulLp2 P hTP +
        totalCenterOp (probMeasureModel 𝒳) P
          (etaOp (fun Q ↦ expOp (constRV X) Q * expOp (constRV Y) Q)) =
      totalCenterOp (probMeasureModel 𝒳) P
          (etaOp (expOp (mulOp (constRV X) (constRV Y)))) +
        eta P cov[X, Y; P] := by
  have hXY_bdd := bdd_mul hX_bdd hY_bdd
  have hX2 : MemLp X 2 P := memLp_of_bounded_measurable hX_meas hX_bdd 2
  have hY2 : MemLp Y 2 P := memLp_of_bounded_measurable hY_meas hY_bdd 2
  have hXY2 : MemLp (fun x ↦ X x * Y x) 2 P :=
    memLp_mul_of_bounded_measurable hX_meas hX_bdd hY_meas hY_bdd 2
  have hTmul : totalCenterOp (probMeasureModel 𝒳) P
        (etaOp (fun Q ↦ expOp (constRV X) Q * expOp (constRV Y) Q)) =
      (∫ x, Y x ∂P) • centerOp P (hX2.toLp X) +
        (∫ x, X x ∂P) • centerOp P (hY2.toLp Y) := by
    rw [totalCenterOp_etaOp]
    exact scalarCanonicalGradient_mul_mean_probMeasureModel hX_meas hX_bdd hY_meas hY_bdd hX2 hY2
  have hTxy : totalCenterOp (probMeasureModel 𝒳) P
        (etaOp (expOp (mulOp (constRV X) (constRV Y)))) =
      centerOp P (hXY2.toLp (fun x ↦ X x * Y x)) := by
    rw [totalCenterOp_etaOp]
    exact scalarCanonicalGradient_mean_probMeasureModel (hX_meas.mul hY_meas) hXY_bdd hXY2
  have hTX := (prop_cent_exp_probMeasureModel hX_meas hX_bdd hY_meas hY_bdd hX2 hY2).2.1
  have hTY := (prop_cent_exp_probMeasureModel hX_meas hX_bdd hY_meas hY_bdd hX2 hY2).2.2
  rw [commCenterExp_def] at hTX hTY
  have hcov : cov[X, Y; P] = (∫ x, X x * Y x ∂P) - (∫ x, X x ∂P) * (∫ x, Y x ∂P) := by
    rw [covariance_eq_sub hX2 hY2]; rfl
  rw [hTmul, hTxy]
  refine Lp.ext ?_
  have hL1 := Lp.coeFn_add (mulLp2 P hTP) ((∫ x, Y x ∂P) • centerOp P (hX2.toLp X) +
    (∫ x, X x ∂P) • centerOp P (hY2.toLp Y))
  have hR1 := Lp.coeFn_add (centerOp P (hXY2.toLp (fun x ↦ X x * Y x))) (eta P cov[X, Y; P])
  have h_smul_add := Lp.coeFn_add ((∫ x, Y x ∂P) • centerOp P (hX2.toLp X))
    ((∫ x, X x ∂P) • centerOp P (hY2.toLp Y))
  have h_smulX := Lp.coeFn_smul (∫ x, Y x ∂P) (centerOp P (hX2.toLp X))
  have h_smulY := Lp.coeFn_smul (∫ x, X x ∂P) (centerOp P (hY2.toLp Y))
  filter_upwards [hL1, hR1, mulLp2_ae_eq P hTP, hTX, hTY, h_smul_add, h_smulX, h_smulY,
    centerOp_ae_eq P (hX2.toLp X), centerOp_ae_eq P (hY2.toLp Y),
    centerOp_ae_eq P (hXY2.toLp (fun x ↦ X x * Y x)), eta_ae_eq_const P cov[X, Y; P],
    hX2.coeFn_toLp, hY2.coeFn_toLp, hXY2.coeFn_toLp]
    with x hl1 hr1 hmul htx hty hsa hsx hsy hcx hcy hcxy heta hxx hyy hxyy
  rw [hl1, hr1, Pi.add_apply, Pi.add_apply, hmul, htx, hty, hsa, Pi.add_apply, hsx, hsy,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hcx, hcy, hxx, hyy,
    expFunctional_toLp hX2, expFunctional_toLp hY2, hcxy, hxyy, expFunctional_toLp hXY2, heta, hcov]
  ring

/-- Corollary (`arxiv.tex:218-225`) on `dominatedBoundedModel P` for any $X, Y \in L^4(P)$:
$T(PX) T(PY) + T(PX \cdot PY) = T(P(XY)) + \mathrm{Cov}_P(X, Y)$ in $L^2(P)$. -/
theorem cor_leibniz_dominated {P : Measure 𝒳} [IsProbabilityMeasure P]
    {X Y : 𝒳 → ℝ} (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P)
    (hTP : MemLp (fun x ↦
      (totalCenterOp (dominatedBoundedModel P) P (etaOp (expOp (constRV X)))) x *
      (totalCenterOp (dominatedBoundedModel P) P (etaOp (expOp (constRV Y)))) x) 2 P :=
      memLp_totalCenterOp_etaOp_expOp_mul_dominated hX4 hY4) :
    mulLp2 P hTP +
        totalCenterOp (dominatedBoundedModel P) P
          (etaOp (fun Q ↦ expOp (constRV X) Q * expOp (constRV Y) Q)) =
      totalCenterOp (dominatedBoundedModel P) P
          (etaOp (expOp (mulOp (constRV X) (constRV Y)))) +
        eta P cov[X, Y; P] := by
  have hX2 : MemLp X 2 P := hX4.mono_exponent (by norm_num)
  have hY2 : MemLp Y 2 P := hY4.mono_exponent (by norm_num)
  have hXY2 : MemLp (fun x ↦ X x * Y x) 2 P := memLp_mul_two_of_four hX4 hY4
  have hTmul : totalCenterOp (dominatedBoundedModel P) P
        (etaOp (fun Q ↦ expOp (constRV X) Q * expOp (constRV Y) Q)) =
      (∫ x, Y x ∂P) • centerOp P (hX2.toLp X) +
        (∫ x, X x ∂P) • centerOp P (hY2.toLp Y) := by
    rw [totalCenterOp_etaOp]
    exact scalarCanonicalGradient_mul_mean_dominated hX2 hY2
  have hTxy : totalCenterOp (dominatedBoundedModel P) P
        (etaOp (expOp (mulOp (constRV X) (constRV Y)))) =
      centerOp P (hXY2.toLp (fun x ↦ X x * Y x)) := by
    rw [totalCenterOp_etaOp]
    exact scalarCanonicalGradient_mean_dominated hXY2
  have hTX := (prop_cent_exp_dominated hX2 hY2).2.1
  have hTY := (prop_cent_exp_dominated hX2 hY2).2.2
  rw [commCenterExp_def] at hTX hTY
  have hcov : cov[X, Y; P] = (∫ x, X x * Y x ∂P) - (∫ x, X x ∂P) * (∫ x, Y x ∂P) := by
    rw [covariance_eq_sub hX2 hY2]; rfl
  rw [hTmul, hTxy]
  refine Lp.ext ?_
  have hL1 := Lp.coeFn_add (mulLp2 P hTP) ((∫ x, Y x ∂P) • centerOp P (hX2.toLp X) +
    (∫ x, X x ∂P) • centerOp P (hY2.toLp Y))
  have hR1 := Lp.coeFn_add (centerOp P (hXY2.toLp (fun x ↦ X x * Y x))) (eta P cov[X, Y; P])
  have h_smul_add := Lp.coeFn_add ((∫ x, Y x ∂P) • centerOp P (hX2.toLp X))
    ((∫ x, X x ∂P) • centerOp P (hY2.toLp Y))
  have h_smulX := Lp.coeFn_smul (∫ x, Y x ∂P) (centerOp P (hX2.toLp X))
  have h_smulY := Lp.coeFn_smul (∫ x, X x ∂P) (centerOp P (hY2.toLp Y))
  filter_upwards [hL1, hR1, mulLp2_ae_eq P hTP, hTX, hTY, h_smul_add, h_smulX, h_smulY,
    centerOp_ae_eq P (hX2.toLp X), centerOp_ae_eq P (hY2.toLp Y),
    centerOp_ae_eq P (hXY2.toLp (fun x ↦ X x * Y x)), eta_ae_eq_const P cov[X, Y; P],
    hX2.coeFn_toLp, hY2.coeFn_toLp, hXY2.coeFn_toLp]
    with x hl1 hr1 hmul htx hty hsa hsx hsy hcx hcy hcxy heta hxx hyy hxyy
  rw [hl1, hr1, Pi.add_apply, Pi.add_apply, hmul, htx, hty, hsa, Pi.add_apply, hsx, hsy,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hcx, hcy, hxx, hyy,
    expFunctional_toLp hX2, expFunctional_toLp hY2, hcxy, hxyy, expFunctional_toLp hXY2, heta, hcov]
  ring

/-- Corollary `cor:cov` (`arxiv.tex:228-236`) on `probMeasureModel 𝒳`:
$T(PX) T(PY) = T(\mathrm{Cov}_P(X, Y)) + \mathrm{Cov}_P(X, Y)$ in $L^2(P)$. -/
theorem cor_cov_probMeasureModel {P : Measure 𝒳} [IsProbabilityMeasure P]
    {X Y : 𝒳 → ℝ} (hX_meas : Measurable X) (hX_bdd : ∃ C : ℝ, ∀ x, |X x| ≤ C)
    (hY_meas : Measurable Y) (hY_bdd : ∃ C : ℝ, ∀ x, |Y x| ≤ C)
    (hTP : MemLp (fun x ↦
      (totalCenterOp (probMeasureModel 𝒳) P (etaOp (expOp (constRV X)))) x *
      (totalCenterOp (probMeasureModel 𝒳) P (etaOp (expOp (constRV Y)))) x) 2 P :=
      memLp_totalCenterOp_etaOp_expOp_mul_probMeasureModel hX_meas hX_bdd hY_meas hY_bdd) :
    mulLp2 P hTP =
      totalCenterOp (probMeasureModel 𝒳) P (etaOp (fun Q ↦ cov[X, Y; Q])) +
        eta P cov[X, Y; P] := by
  have hTcov :=
    (scalarCanonicalGradient_cov_probMeasureModel (P := P) hX_meas hX_bdd hY_meas hY_bdd).2
  have hTX := (prop_cent_exp_probMeasureModel (P := P) hX_meas hX_bdd hY_meas hY_bdd).2.1
  have hTY := (prop_cent_exp_probMeasureModel (P := P) hX_meas hX_bdd hY_meas hY_bdd).2.2
  rw [commCenterExp_def] at hTX hTY
  conv_rhs => rw [totalCenterOp_etaOp]
  refine Lp.ext ?_
  have hR1 := Lp.coeFn_add
    (scalarCanonicalGradient (probMeasureModel 𝒳) (fun Q ↦ cov[X, Y; Q]) P) (eta P cov[X, Y; P])
  filter_upwards [mulLp2_ae_eq P hTP, hR1, hTcov, eta_ae_eq_const P cov[X, Y; P], hTX, hTY]
    with x hmul hr1 hcov heta htx hty
  rw [hmul, hr1, Pi.add_apply, hcov, heta, htx, hty]
  ring

/-- Corollary `cor:cov` (`arxiv.tex:228-236`) on `dominatedBoundedModel P` for any
$X, Y \in L^4(P)$:
$T(PX) T(PY) = T(\mathrm{Cov}_P(X, Y)) + \mathrm{Cov}_P(X, Y)$ in $L^2(P)$. -/
theorem cor_cov_dominated {P : Measure 𝒳} [IsProbabilityMeasure P]
    {X Y : 𝒳 → ℝ} (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P)
    (hTP : MemLp (fun x ↦
      (totalCenterOp (dominatedBoundedModel P) P (etaOp (expOp (constRV X)))) x *
      (totalCenterOp (dominatedBoundedModel P) P (etaOp (expOp (constRV Y)))) x) 2 P :=
      memLp_totalCenterOp_etaOp_expOp_mul_dominated hX4 hY4) :
    mulLp2 P hTP =
      totalCenterOp (dominatedBoundedModel P) P (etaOp (fun Q ↦ cov[X, Y; Q])) +
        eta P cov[X, Y; P] := by
  have hX2 : MemLp X 2 P := hX4.mono_exponent (by norm_num)
  have hY2 : MemLp Y 2 P := hY4.mono_exponent (by norm_num)
  have hTcov := (scalarCanonicalGradient_cov_dominated hX4 hY4).2
  have hTX := (prop_cent_exp_dominated hX2 hY2).2.1
  have hTY := (prop_cent_exp_dominated hX2 hY2).2.2
  rw [commCenterExp_def] at hTX hTY
  conv_rhs => rw [totalCenterOp_etaOp]
  refine Lp.ext ?_
  have hR1 := Lp.coeFn_add
    (scalarCanonicalGradient (dominatedBoundedModel P) (fun Q ↦ cov[X, Y; Q]) P)
    (eta P cov[X, Y; P])
  filter_upwards [mulLp2_ae_eq P hTP, hR1, hTcov, eta_ae_eq_const P cov[X, Y; P], hTX, hTY]
    with x hmul hr1 hcov heta htx hty
  rw [hmul, hr1, Pi.add_apply, hcov, heta, htx, hty]
  ring

/-- Linearity identity in the proof of Corollary `cor:cov` (`arxiv.tex:234-236`) on
`probMeasureModel 𝒳`: $T(\mathrm{Cov}_P(X, Y)) = T(P(XY)) - T(PX \cdot PY)$. -/
theorem totalCenterOp_cov_eq_sub_probMeasureModel (P : Measure 𝒳) [IsProbabilityMeasure P]
    {X Y : 𝒳 → ℝ} (hX_meas : Measurable X) (hX_bdd : ∃ C : ℝ, ∀ x, |X x| ≤ C)
    (hY_meas : Measurable Y) (hY_bdd : ∃ C : ℝ, ∀ x, |Y x| ≤ C) :
    totalCenterOp (probMeasureModel 𝒳) P (etaOp (fun Q ↦ cov[X, Y; Q])) =
      totalCenterOp (probMeasureModel 𝒳) P (etaOp (expOp (mulOp (constRV X) (constRV Y)))) -
        totalCenterOp (probMeasureModel 𝒳) P
          (etaOp (fun Q ↦ expOp (constRV X) Q * expOp (constRV Y) Q)) := by
  have hXY_bdd := bdd_mul hX_bdd hY_bdd
  have hX2 : MemLp X 2 P := memLp_of_bounded_measurable hX_meas hX_bdd 2
  have hY2 : MemLp Y 2 P := memLp_of_bounded_measurable hY_meas hY_bdd 2
  have hXY2 : MemLp (fun x ↦ X x * Y x) 2 P :=
    memLp_mul_of_bounded_measurable hX_meas hX_bdd hY_meas hY_bdd 2
  have h_eq1 : expOp (mulOp (constRV X) (constRV Y)) = fun Q ↦ ∫ x, X x * Y x ∂Q := rfl
  have h_eq2 : (fun Q ↦ expOp (constRV X) Q * expOp (constRV Y) Q) =
      fun Q ↦ (∫ x, X x ∂Q) * (∫ x, Y x ∂Q) := rfl
  rw [totalCenterOp_etaOp, totalCenterOp_etaOp, totalCenterOp_etaOp, h_eq1, h_eq2,
    (scalarCanonicalGradient_cov_probMeasureModel hX_meas hX_bdd hY_meas hY_bdd
      hX2 hY2 hXY2).1,
    scalarCanonicalGradient_mean_probMeasureModel (X := fun x ↦ X x * Y x)
      (hX_meas.mul hY_meas) hXY_bdd hXY2,
    scalarCanonicalGradient_mul_mean_probMeasureModel hX_meas hX_bdd hY_meas hY_bdd hX2 hY2]

/-- Linearity identity in the proof of Corollary `cor:cov` (`arxiv.tex:234-236`) on
`dominatedBoundedModel P` for any $X, Y \in L^4(P)$:
$T(\mathrm{Cov}_P(X, Y)) = T(P(XY)) - T(PX \cdot PY)$. -/
theorem totalCenterOp_cov_eq_sub_dominated (P : Measure 𝒳) [IsProbabilityMeasure P]
    {X Y : 𝒳 → ℝ} (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P) :
    totalCenterOp (dominatedBoundedModel P) P (etaOp (fun Q ↦ cov[X, Y; Q])) =
      totalCenterOp (dominatedBoundedModel P) P (etaOp (expOp (mulOp (constRV X) (constRV Y)))) -
        totalCenterOp (dominatedBoundedModel P) P
          (etaOp (fun Q ↦ expOp (constRV X) Q * expOp (constRV Y) Q)) := by
  have hX2 : MemLp X 2 P := hX4.mono_exponent (by norm_num)
  have hY2 : MemLp Y 2 P := hY4.mono_exponent (by norm_num)
  have hXY2 : MemLp (fun x ↦ X x * Y x) 2 P := memLp_mul_two_of_four hX4 hY4
  have h_eq1 : expOp (mulOp (constRV X) (constRV Y)) = fun Q ↦ ∫ x, X x * Y x ∂Q := rfl
  have h_eq2 : (fun Q ↦ expOp (constRV X) Q * expOp (constRV Y) Q) =
      fun Q ↦ (∫ x, X x ∂Q) * (∫ x, Y x ∂Q) := rfl
  rw [totalCenterOp_etaOp, totalCenterOp_etaOp, totalCenterOp_etaOp, h_eq1, h_eq2,
    (scalarCanonicalGradient_cov_dominated hX4 hY4).1,
    scalarCanonicalGradient_mean_dominated hXY2,
    scalarCanonicalGradient_mul_mean_dominated hX2 hY2]

end Corollaries

end Papers.arxiv_2508_09102
