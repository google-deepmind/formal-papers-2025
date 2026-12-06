module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Blom, Samuel A. Hokamp, Alejandro
   Jimenez, Jacob Laubacher, "Properties of reproducing kernel Hilbert spaces of a group
   action", arXiv:2504.10701, https://arxiv.org/abs/2504.10701. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ReproducingKernel.GroupInvariant

/-!
# Preliminaries for Reproducing Kernel Hilbert Spaces of a Group Action

This module formalizes Sections 1 and 2 of Blom, Hokamp, Jimenez, and Laubacher,
*Properties of reproducing kernel Hilbert spaces of a group action* (`arXiv:2504.10701`):

- Section 1 (`nagelRudinHokampConjecture`): the Nagel–Rudin–Hokamp direct-sum conjecture for
  closed `G`-invariant subspaces of `C(X, ℂ)`.
- Section 2 (`paperInner`, `rkhsInner`, `paperInner_smulComp_smulComp`,
  `paperInner_smulComp_left`): the `G`-invariant Borel probability measure
  `μ = MeasureTheory.homogeneousMeasure G X`, the sesquilinear inner product
  `[f, g] = ∫ x, f(x) \overline{g(x)} dμ(x)` (linear in the first argument and
  conjugate-linear in the second), and its `G`-invariance properties (Lemma 2.1).
- Theorem 2.2 (`hokamp_theorem_3_5`, Theorem 3.5 of Hokamp 2023): for a nontrivial closed
  `G`-invariant subspace `H ≤ C(X, ℂ)` closed in `L²(μ)`, each `x ∈ X` has a unique reproducing
  kernel `K_x` satisfying `f(x) = [f, K_x]` and properties (1)–(5).
- Theorem 2.3 (`cauchy_schwarz_inequality`, `cauchy_schwarz_eq_iff`): the Cauchy–Schwarz
  inequality and the repaired equality characterization
  `|[u, v]| = ‖u‖ * ‖v‖ ↔ v = 0 ∨ ∃ c, u = c • v`.

## Main declarations

- `Papers.arxiv_2504_10701.nagelRudinHokampConjecture`: Section 1 conjecture.
- `Papers.arxiv_2504_10701.groupMeasure`, `Papers.arxiv_2504_10701.actionMap`,
  `Papers.arxiv_2504_10701.paperInner`, `Papers.arxiv_2504_10701.rkhsInner`: Section 2 setup.
- `Papers.arxiv_2504_10701.paperInner_smulComp_smulComp`,
  `Papers.arxiv_2504_10701.paperInner_smulComp_left`: Section 2 Lemma 2.1.
- `Papers.arxiv_2504_10701.kernelAt`, `Papers.arxiv_2504_10701.reproducing_kernelAt`,
  `Papers.arxiv_2504_10701.unique_kernelAt`, `Papers.arxiv_2504_10701.hokamp_theorem_3_5`:
  Section 2 Theorem 2.2.
- `Papers.arxiv_2504_10701.cauchy_schwarz_inequality`,
  `Papers.arxiv_2504_10701.cauchy_schwarz_eq_iff`,
  `Papers.arxiv_2504_10701.cauchy_schwarz_eq_iff_of_ne_zero`: Section 2 Theorem 2.3.

## Source correspondence

`main.tex` (`arXiv:2504.10701`):
- Section 1 Conjecture (`main.tex:95-97`): `nagelRudinHokampConjecture`.
- Section 2 Equations (2.1)–(2.2) (`main.tex:113-120`):
  `groupMeasure`, `actionMap`, `paperInner`, `rkhsInner`.
- Section 2 Lemma (`main.tex:123-129`): `paperInner_smulComp_smulComp`,
  `paperInner_smulComp_left`.
- Section 2 Theorem 2.2 (`main.tex:135-148`): `kernelAt`,
  `reproducing_kernelAt`, `unique_kernelAt`, `hokamp_theorem_3_5`.
- Section 2 Theorem 2.3 (`main.tex:156-162`): `cauchy_schwarz_inequality`,
  `cauchy_schwarz_eq_iff`, `cauchy_schwarz_eq_iff_of_ne_zero`.

## Formalization Notes

- Section 2 Cauchy–Schwarz addendum (`main.tex:161`): the equality condition `|[x, y]| = ‖x‖₂ ‖y‖₂`
  is stated as `x = λ y` without guarding `y = 0` (when `x ≠ 0` and `y = 0`, equality holds
  without `x` being a scalar multiple of `y`). `cauchy_schwarz_eq_iff` records the exact
  characterization `v = 0 ∨ ∃ c : ℂ, u = c • v`.
-/

public section

open scoped InnerProductSpace
open MeasureTheory

namespace Papers.arxiv_2504_10701

open PaperLib.Analysis.ReproducingKernel

/-- Section 1 Conjecture (`main.tex:95-97`, Nagel–Rudin–Hokamp): for a compact group `G` acting
continuously and transitively on a compact Hausdorff space `X`, there exists a collection `𝒢` of
closed, pairwise `L²`-orthogonal, minimal `G`-invariant subspaces of `C(X, ℂ)` such that every
closed `G`-invariant subspace `H ≤ C(X, ℂ)` is the closed direct sum of a unique subcollection
`𝒮 ⊆ 𝒢`. -/
@[nolint defsWithUnderscore]
def nagelRudinHokampConjecture.{u, v} : Prop :=
  ∀ (G : Type u) (X : Type v)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    [MulAction G X] [ContinuousSMul G X] [MulAction.IsPretransitive G X]
    [MeasurableSpace X] [BorelSpace X],
    ∃ 𝒢 : Set (Submodule ℂ C(X, ℂ)),
      (∀ K ∈ 𝒢, IsClosed (K : Set C(X, ℂ)) ∧
        IsMinimalActionInvariant G K) ∧
      𝒢.Pairwise (IsL2Orthogonal (MeasureTheory.homogeneousMeasure G X)) ∧
      ∀ (H : Submodule ℂ C(X, ℂ)),
        IsClosed (H : Set C(X, ℂ)) →
        IsActionInvariant G H →
        ∃! 𝒮 : Set (Submodule ℂ C(X, ℂ)),
          𝒮 ⊆ 𝒢 ∧ (sSup 𝒮).topologicalClosure = H

section ActionMap

variable (G : Type*) (X : Type*) [SMul G X]

/-- The translation map `φ_α : X → X` given by `φ_α(x) = α • x` (`main.tex:109`). -/
@[nolint defsWithUnderscore]
abbrev actionMap (α : G) (x : X) : X :=
  α • x

end ActionMap

section InvariantMeasure

variable (G : Type*) (X : Type*)
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable [TopologicalSpace X] [Nonempty X]
variable [MulAction G X] [ContinuousSMul G X]
variable [MeasurableSpace X] [BorelSpace X]

/-- The unique regular `G`-invariant Borel probability measure `μ` on `X` (`main.tex:113`). -/
@[nolint defsWithUnderscore]
noncomputable abbrev groupMeasure : Measure X :=
  MeasureTheory.homogeneousMeasure G X

/-- The paper's sesquilinear inner product `[f, g] = ∫ x, f(x) * conj (g(x)) dμ(x)` on `C(X, ℂ)`
(`main.tex:119`), linear in the first argument and conjugate-linear in the second. -/
@[nolint defsWithUnderscore]
noncomputable def paperInner (f g : C(X, ℂ)) : ℂ :=
  ∫ x, f x * starRingEnd ℂ (g x) ∂groupMeasure G X

/-- Equation (2.1) (`main.tex:114-116`): `G`-invariance of the integral
against `groupMeasure G X`. -/
theorem integral_groupMeasure_smul (f : C(X, ℂ)) (α : G) :
    ∫ x, f (actionMap G X α x) ∂groupMeasure G X = ∫ x, f x ∂groupMeasure G X :=
  MeasureTheory.integral_homogeneousMeasure_smul f α

/-- Section 2 Lemma (`main.tex:123-129`), part (1): `[f ∘ φ_α, g ∘ φ_α] = [f, g]`. -/
theorem paperInner_smulComp_smulComp (f g : C(X, ℂ)) (α : G) :
    paperInner G X (smulComp α f) (smulComp α g) = paperInner G X f g := by
  unfold paperInner
  simpa [smulComp_apply] using
    MeasureTheory.integral_homogeneousMeasure_smul
      (fun x ↦ f x * starRingEnd ℂ (g x)) α

/-- Section 2 Lemma (`main.tex:123-129`), part (2): `[f ∘ φ_α, g] = [f, g ∘ φ_{α⁻¹}]`. -/
theorem paperInner_smulComp_left (f g : C(X, ℂ)) (α : G) :
    paperInner G X (smulComp α f) g = paperInner G X f (smulComp α⁻¹ g) := by
  calc
    paperInner G X (smulComp α f) g
        = paperInner G X (smulComp α⁻¹ (smulComp α f)) (smulComp α⁻¹ g) :=
          (paperInner_smulComp_smulComp G X (smulComp α f) g α⁻¹).symm
    _ = paperInner G X f (smulComp α⁻¹ g) := by
          rw [← smulComp_mul, mul_inv_cancel, smulComp_one]

section L2Space

variable [CompactSpace X]

/-- The `L²(μ)` subspace realization of a subspace `H ≤ C(X, ℂ)`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev HSpace (H : Submodule ℂ C(X, ℂ)) : Submodule ℂ (Lp ℂ 2 (groupMeasure G X)) :=
  l2Submodule (groupMeasure G X) H

/-- The paper's inner product `[u, v] = ⟪v, u⟫_ℂ` on `HSpace G X H`, matching `[f, g]` in
Equation (2.2) (`main.tex:119`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def rkhsInner {H : Submodule ℂ C(X, ℂ)} (u v : HSpace G X H) : ℂ :=
  ⟪v, u⟫_ℂ

theorem rkhsInner_def {H : Submodule ℂ C(X, ℂ)} (u v : HSpace G X H) :
    rkhsInner G X u v = ⟪v, u⟫_ℂ :=
  rfl

theorem rkhsInner_conj_symm {H : Submodule ℂ C(X, ℂ)} (u v : HSpace G X H) :
    rkhsInner G X u v = starRingEnd ℂ (rkhsInner G X v u) :=
  (inner_conj_symm v u).symm

theorem rkhsInner_self_eq_norm_sq {H : Submodule ℂ C(X, ℂ)} (u : HSpace G X H) :
    rkhsInner G X u u = (‖u‖ ^ 2 : ℂ) := by
  unfold rkhsInner
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

variable [MulAction.IsPretransitive G X]

theorem rkhsInner_eq_paperInner (H : Submodule ℂ C(X, ℂ))
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (u v : HSpace G X H) :
    rkhsInner G X u v =
      paperInner G X
        ((toL2Equiv (groupMeasure G X) H).symm u : C(X, ℂ))
        ((toL2Equiv (groupMeasure G X) H).symm v : C(X, ℂ)) := by
  unfold rkhsInner paperInner
  rw [inner_l2Submodule_eq_integral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [mul_comm]

/-- The reproducing kernel `K_x ∈ HSpace G X H` at `x : X` (`main.tex:136`). -/
@[nolint defsWithUnderscore]
noncomputable abbrev kernelAt (H : Submodule ℂ C(X, ℂ))
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (x : X) : HSpace G X H :=
  kerAt (groupMeasure G X) H x

/-- Reproducing property `f(x) = [f, K_x]` (`main.tex:138`). -/
@[simp]
theorem reproducing_kernelAt (H : Submodule ℂ C(X, ℂ))
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (u : HSpace G X H) (x : X) :
    rkhsInner G X u (kernelAt G X H x) = (u : X → ℂ) x :=
  reproducing_kerAt (groupMeasure G X) H u x

/-- Uniqueness of the reproducing kernel `K_x` (`main.tex:136`). -/
theorem unique_kernelAt (H : Submodule ℂ C(X, ℂ))
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (x : X) (w : HSpace G X H)
    (hw : ∀ u : HSpace G X H, rkhsInner G X u w = (u : X → ℂ) x) :
    w = kernelAt G X H x :=
  unique_kerAt (groupMeasure G X) H x w hw

/-- Theorem 2.2 (Theorem 3.5 from Hokamp 2023, `main.tex:135-148`):
for a nontrivial, closed `G`-invariant subspace `H ≤ C(X, ℂ)` that is closed in `L²(μ)`,
`HSpace G X H` is a reproducing kernel Hilbert space whose kernels `K_x` satisfy properties
(1)–(5). -/
theorem hokamp_theorem_3_5
    (H : Submodule ℂ C(X, ℂ)) [Nontrivial H]
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (hH : IsActionInvariant G H) :
    (∀ (u : HSpace G X H) (x : X), rkhsInner G X u (kernelAt G X H x) = (u : X → ℂ) x) ∧
    (∀ x y : X, (kernelAt G X H x : X → ℂ) y = starRingEnd ℂ ((kernelAt G X H y : X → ℂ) x)) ∧
    (∀ u : HSpace G X H,
      u = ∫ x, (u : X → ℂ) x • kernelAt G X H x ∂groupMeasure G X) ∧
    (∀ (α : G) (x y : X),
      (kernelAt G X H (actionMap G X α x) : X → ℂ) y =
        (kernelAt G X H x : X → ℂ) (actionMap G X α⁻¹ y)) ∧
    (∀ (α : G) (x y : X), α • x = x →
      (kernelAt G X H x : X → ℂ) (actionMap G X α y) = (kernelAt G X H x : X → ℂ) y) ∧
    (∀ x y : X,
      (kernelAt G X H x : X → ℂ) x = (kernelAt G X H y : X → ℂ) y ∧
      ((kernelAt G X H x : X → ℂ) x).im = 0 ∧
      0 < ((kernelAt G X H x : X → ℂ) x).re) := by
  refine ⟨fun u x ↦ reproducing_kernelAt G X H u x,
    fun x y ↦ kerAt_apply_symm (groupMeasure G X) H x y,
    fun u ↦ eq_integral_smul_kerAt H hH u,
    fun α x y ↦ kerAt_smul_apply H hH α x y,
    fun α x y hα ↦ kerAt_apply_smul_of_stabilizer H hH hα y, ?_⟩
  intro x y
  refine ⟨kerAt_diag_eq H hH x y, ?_,
    kerAt_diag_re_pos H hH x⟩
  exact Complex.conj_eq_iff_im.mp
    (kerAt_apply_symm (groupMeasure G X) H x x).symm

end L2Space

end InvariantMeasure

section CauchySchwarz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Section 2 Theorem 2.3 (`main.tex:156-160`): Cauchy–Schwarz inequality
`‖⟪y, x⟫_ℂ‖ ≤ ‖x‖ * ‖y‖`. -/
theorem cauchy_schwarz_inequality (x y : E) :
    ‖⟪y, x⟫_ℂ‖ ≤ ‖x‖ * ‖y‖ := by
  rw [norm_inner_symm]
  exact norm_inner_le_norm x y

/-- Repaired Section 2 Theorem 2.3 addendum (`main.tex:161`): Cauchy–Schwarz equality holds
if and only if `y = 0` or `x = c • y` for some scalar `c : ℂ`. -/
theorem cauchy_schwarz_eq_iff (x y : E) :
    ‖⟪y, x⟫_ℂ‖ = ‖x‖ * ‖y‖ ↔ y = 0 ∨ ∃ c : ℂ, x = c • y := by
  by_cases hy : y = 0
  · subst hy
    simp
  · by_cases hx : x = 0
    · subst hx
      simp only [inner_zero_right, norm_zero, zero_mul, true_iff]
      exact Or.inr ⟨0, by simp⟩
    · rw [norm_inner_symm, norm_inner_eq_norm_iff hx hy]
      constructor
      · rintro ⟨r, hr, hyr⟩
        right
        exact ⟨r⁻¹, by rw [hyr, inv_smul_smul₀ hr]⟩
      · rintro (rfl | ⟨c, rfl⟩)
        · exact absurd rfl hy
        · have hc : c ≠ 0 := by
            rintro rfl
            exact hx (zero_smul ℂ y)
          exact ⟨c⁻¹, inv_ne_zero hc, (inv_smul_smul₀ hc y).symm⟩

/-- Section 2 Theorem 2.3 addendum (`main.tex:161`) under `y ≠ 0`: equality holds iff
`x = c • y`. -/
theorem cauchy_schwarz_eq_iff_of_ne_zero {x y : E} (hy : y ≠ 0) :
    ‖⟪y, x⟫_ℂ‖ = ‖x‖ * ‖y‖ ↔ ∃ c : ℂ, x = c • y := by
  rw [cauchy_schwarz_eq_iff]
  simp [hy]

end CauchySchwarz

end Papers.arxiv_2504_10701
