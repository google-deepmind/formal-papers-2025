module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phanindra Tallapragada, "Flow primitives
   and infinitesimal generators of Perron-Frobenius and Koopman operators", arXiv:2511.07832
   (v1), https://arxiv.org/abs/2511.07832. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Papers.arxiv_2511_07832.Operators
public import TauCeti.Dynamics.Flow.LieBracket

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Generator Commutators, Operator Exponentials, and Commuting Flows

This module formalizes Section 3.1 and the nested-bracket identities of Section 3.2 of Phanindra
Tallapragada, *"Flow primitives and infinitesimal generators of Perron-Frobenius and Koopman
operators"* (`arXiv:2511.07832v1`), under standard Lean axioms on `EuclideanSpace ℝ (Fin n)`,
`TauCeti.flowOfLipschitz`, `VectorField.lieBracket`, and `NormedSpace.exp`.

## Main declarations

- **Generator algebra & calculus**: `pfGenerator_sum_field`, `koopmanGenerator_sum_field`,
  `pfGenerator_sub_field`, `koopmanGenerator_sub_field`, `koopmanGenerator_mul`,
  `contDiff_koopmanGenerator`, `contDiff_pfGenerator`, `koopmanGenerator_coord`,
  `pfGenerator_const_one`, `pfGenerator_coord`.
- **Exponentials & commuting flows**: `hasSum_exp_smul_clm`, `exp_smul_add_eq_comp_of_commute`,
  `exp_smul_add_eq_comp_of_comp_eq`, `flowOfLipschitz_add_eq_comp_of_lieBracket_eq_zero`,
  `pfDensity_flowOfLipschitz_add_eq_comp`, `koopmanDensity_flowOfLipschitz_add_eq_comp`,
  `koopmanDensity_flowOfLipschitz_add_eq_comp_symm`, `pfDensity_flowOfLipschitz_comm`,
  `koopmanDensity_flowOfLipschitz_comm`, `pfDensity_flowOfLipschitz_add_of_commute_pfGenerator`,
  `koopmanDensity_flowOfLipschitz_add_of_commute_koopmanGenerator`.
- **Commutators, Lie brackets & source erratum**: `pfGeneratorCommutator`,
  `koopmanGeneratorCommutator`, `lieBracket_apply_coord`, `koopmanGeneratorCommutator_eq`,
  `vecDiv_lieBracket_eq`, `isDivFree_lieBracket`, `pfGeneratorCommutator_stated`,
  `pfGeneratorCommutator_eq`, `pfGeneratorCommutator_eq_neg_pfGenerator_lieBracket`,
  `pfGeneratorCommutator_eq_of_isDivFree`, `erratum_pfGeneratorCommutator_ne_stated`.
- **Nested brackets & commutation equivalences**: `koopmanGenerator_nested_commutator`,
  `pfGenerator_nested_commutator`, `pfGenerator_nested_commutator_of_isDivFree`,
  `nested_lieBracket_sum_eq`, `koopmanGenerator_nested_commutator_sum`,
  `pfGenerator_nested_commutator_sum`, `lieBracket_eq_zero_iff_koopmanDensity_comm`,
  `lieBracket_eq_zero_iff_pfDensity_comm`,
  `lieBracket_eq_zero_iff_koopmanGeneratorCommutator_eq_zero`,
  `lieBracket_eq_zero_iff_pfGeneratorCommutator_eq_zero`.
- **Planar benchmark systems**: `example1_g`, `example1_h`, `isDivFree_example1_g`,
  `isDivFree_example1_h`, `lieBracket_example1_eq_zero`, `pfDensity_example1_add_eq_comp`,
  `koopmanDensity_example1_add_eq_comp`, `example2_g`, `example2_h`,
  `not_isDivFree_example2_g`, `not_isDivFree_example2_h`, `lieBracket_example2_eq_zero`,
  `pfGeneratorCommutator_example2_eq_zero`, `koopmanGeneratorCommutator_example2_eq_zero`.

## Source correspondence

Corresponds to `PFK_tallapragada_srep.tex` (`arXiv:2511.07832v1`):
- Section 3.1 (lines 248–323): Eqs. `\eqref{eq:sumA}`–`\eqref{eq:sumC}`, Lemma 1, Definition 1,
  Lemma 2, and Corollary 1.
- Section 3.1 (lines 325–367): Example 1 and Example 2.
- Section 1 (line 137) and Section 3.2 (lines 382–388): Eq. `\eqref{eq:nested}` and nested bracket
  `[(g - h), [g, h]]`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped Nat NNReal

namespace Papers.arxiv_2511_07832

/-! ### Private Calculus and Coordinate Helpers -/

section Helpers

variable {n : ℕ}

private lemma contDiff_coord {m : WithTop ℕ∞} {k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    (hf : ContDiff ℝ m f) (i : Fin k) : ContDiff ℝ m (fun y ↦ f y i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin k) i).contDiff.comp hf

private lemma contDiff_proj_coord (j : Fin n) :
    ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin n) ↦ y j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j).contDiff

private lemma coordDeriv_eq_deriv {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} {d : ℝ}
    (hg : DifferentiableAt ℝ g x)
    (hline : HasDerivAt (fun s : ℝ ↦ g (x + s • EuclideanSpace.single i 1)) d 0) :
    coordDeriv i g x = d := by
  have hγ : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i 1)).const_add x
  have h := hg.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp)
  change HasDerivAt (fun s : ℝ ↦ g (x + s • EuclideanSpace.single i 1))
    (coordDeriv i g x) 0 at h
  exact h.unique hline

private lemma coordDeriv_fin2_line {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ ⊤ f) {x : EuclideanSpace ℝ (Fin 2)} {i : Fin 2}
    {g : ℝ → ℝ} {d : ℝ}
    (heq : ∀ s : ℝ, f (x + s • EuclideanSpace.single i 1) = g s)
    (hd : HasDerivAt (fun s : ℝ ↦ x i + s) 1 0 → HasDerivAt g d 0) :
    coordDeriv i f x = d := by
  refine coordDeriv_eq_deriv (hf.differentiable (by norm_num) x) ?_
  simpa only [funext heq] using hd ((hasDerivAt_id 0).const_add (x i))

private lemma abs_det_fderiv_comp
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f (g x)) (hg : DifferentiableAt ℝ g x) :
    |LinearMap.det (fderiv ℝ (f ∘ g) x).toLinearMap| =
      |LinearMap.det (fderiv ℝ f (g x)).toLinearMap| *
        |LinearMap.det (fderiv ℝ g x).toLinearMap| := by
  rw [fderiv_comp x hf hg]
  have hcomp : ((fderiv ℝ f (g x)).comp (fderiv ℝ g x)).toLinearMap =
      (fderiv ℝ f (g x)).toLinearMap.comp (fderiv ℝ g x).toLinearMap := rfl
  rw [hcomp, LinearMap.det_comp, abs_mul]

private lemma pfDensity_comp_flow {Φ₁ Φ₂ : Flow ℝ (EuclideanSpace ℝ (Fin n))}
    (h1 : ∀ t, Differentiable ℝ (Φ₁ t)) (h2 : ∀ t, Differentiable ℝ (Φ₂ t))
    (s t : ℝ) (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pfDensity Φ₁ s (pfDensity Φ₂ t ρ) x =
      ρ ((Φ₂ (-t) ∘ Φ₁ (-s)) x) *
        |LinearMap.det (fderiv ℝ (Φ₂ (-t) ∘ Φ₁ (-s)) x).toLinearMap| := by
  rw [pfDensity_def, pfDensity_def, abs_det_fderiv_comp (h2 (-t) (Φ₁ (-s) x)) (h1 (-s) x),
    Function.comp_apply]; ring

private lemma contDiff_toLp_fin2 {f₀ f₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf₀ : ContDiff ℝ ⊤ f₀) (hf₁ : ContDiff ℝ ⊤ f₁) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![f₀ x, f₁ x]) := by
  have hpi : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ![f₀ x, f₁ x]) := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact hf₀
    · exact hf₁
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi

private lemma norm_le_of_norm_sq_le {E : Type*} [SeminormedAddCommGroup E]
    {v : E} {b : ℝ} (hb : 0 ≤ b) (hsq : ‖v‖ ^ 2 ≤ b ^ 2) : ‖v‖ ≤ b := by
  by_contra! hlt; nlinarith [norm_nonneg v]

end Helpers

/-! ### Generator Additivity, Regularity, and Coordinate Evaluation -/

section GeneratorAlgebra

variable {n : ℕ}

/-- Additivity of the Perron-Frobenius generator in the vector field argument:
$\mathcal{A}_{g + h} \rho = \mathcal{A}_g \rho + \mathcal{A}_h \rho$. -/
theorem pfGenerator_sum_field {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    pfGenerator (g + h) ρ x = pfGenerator g ρ x + pfGenerator h ρ x :=
  pfGenerator_add_field ρ hg hh

/-- Additivity of the Koopman generator in the vector field argument:
$\mathcal{C}_{g + h} \theta = \mathcal{C}_g \theta + \mathcal{C}_h \theta$. -/
theorem koopmanGenerator_sum_field (g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    koopmanGenerator (g + h) θ x = koopmanGenerator g θ x + koopmanGenerator h θ x :=
  koopmanGenerator_add_field g h θ x

/-- Subtractivity of the Perron-Frobenius generator in the vector field argument. -/
theorem pfGenerator_sub_field {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    pfGenerator (g - h) ρ x = pfGenerator g ρ x - pfGenerator h ρ x := by
  have hsub : g - h = fun y ↦ g y + ((-1 : ℝ) • h) y := by ext y i; simp [sub_eq_add_neg]
  rw [hsub, pfGenerator_add_field ρ hg (hh.const_smul (-1 : ℝ))]
  change pfGenerator g ρ x + pfGenerator (fun y ↦ (-1 : ℝ) • h y) ρ x =
    pfGenerator g ρ x - pfGenerator h ρ x
  rw [pfGenerator_smul_field]; ring

/-- Subtractivity of the Koopman generator in the vector field argument. -/
theorem koopmanGenerator_sub_field (g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    koopmanGenerator (g - h) θ x = koopmanGenerator g θ x - koopmanGenerator h θ x := by
  have hsub : g - h = fun y ↦ g y + ((-1 : ℝ) • h y) := by ext y i; simp [sub_eq_add_neg]
  rw [hsub, koopmanGenerator_add_field, koopmanGenerator_smul_field]; ring

/-- Leibniz product rule for the Koopman generator on scalar observables:
$\mathcal{C}_f(\theta_1 \theta_2) = (\mathcal{C}_f \theta_1)\theta_2 +
\theta_1(\mathcal{C}_f \theta_2)$. -/
theorem koopmanGenerator_mul (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {θ₁ θ₂ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hθ₁ : DifferentiableAt ℝ θ₁ x) (hθ₂ : DifferentiableAt ℝ θ₂ x) :
    koopmanGenerator f (fun y ↦ θ₁ y * θ₂ y) x =
      koopmanGenerator f θ₁ x * θ₂ x + θ₁ x * koopmanGenerator f θ₂ x := by
  simp only [koopmanGenerator_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [coordDeriv_mul hθ₁ hθ₂ i]; ring

/-- Decomposition of `pfGenerator` into divergence multiplication and `koopmanGenerator`:
$\mathcal{A}_f \rho = -((\nabla \cdot f)\rho + \mathcal{C}_f \rho)$. -/
theorem pfGenerator_eq_neg_vecDiv_add_koopmanGenerator
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pfGenerator f ρ x = -(vecDiv f x * ρ x + koopmanGenerator f ρ x) := by
  rw [pfGenerator_def, koopmanGenerator_def]
  congr 2; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Smoothness of `koopmanGenerator f θ` when `f` is `ContDiff ℝ m` and `θ` is
`ContDiff ℝ (m + 1)`. -/
theorem contDiff_koopmanGenerator {m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ m f) (hθ : ContDiff ℝ (m + 1 : ℕ) θ) :
    ContDiff ℝ m (koopmanGenerator f θ) := by
  change ContDiff ℝ m (fun x ↦ ∑ i : Fin n, coordDeriv i θ x * f x i)
  exact ContDiff.sum fun i _ ↦ (contDiff_coordDeriv hθ i).mul (contDiff_coord hf i)

/-- Smoothness of `pfGenerator f ρ` when `f` is `ContDiff ℝ (m + 1)` and `ρ` is
`ContDiff ℝ (m + 1)`. -/
theorem contDiff_pfGenerator {m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ (m + 1 : ℕ) f) (hρ : ContDiff ℝ (m + 1 : ℕ) ρ) :
    ContDiff ℝ m (pfGenerator f ρ) := by
  have hm : (m : WithTop ℕ∞) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.le_succ m
  have heq : pfGenerator f ρ = fun x ↦ -(vecDiv f x * ρ x + koopmanGenerator f ρ x) :=
    funext fun x ↦ pfGenerator_eq_neg_vecDiv_add_koopmanGenerator f ρ x
  rw [heq]
  exact ((contDiff_vecDiv hf).mul (hρ.of_le hm)).add
    (contDiff_koopmanGenerator (hf.of_le hm) hρ) |>.neg

/-- Coordinate partial derivative of the `j`-th coordinate projection on `EuclideanSpace ℝ (Fin n)`.
-/
theorem coordDeriv_coord (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordDeriv i (fun y : EuclideanSpace ℝ (Fin n) ↦ y j) x = if i = j then 1 else 0 := by
  have hproj : (fun y : EuclideanSpace ℝ (Fin n) ↦ y j) =
      ⇑(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j) := rfl
  rw [coordDeriv_def, hproj, ContinuousLinearMap.fderiv]
  change (EuclideanSpace.single i (1 : ℝ)) j = if i = j then 1 else 0
  rw [PiLp.single_apply]; by_cases hij : i = j <;> simp [hij, eq_comm]

/-- Evaluating the Koopman generator on the `j`-th coordinate projection extracts `v x j`. -/
@[simp] theorem koopmanGenerator_coord
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    koopmanGenerator v (fun y ↦ y j) x = v x j := by
  rw [koopmanGenerator_def]
  simp only [coordDeriv_coord, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Evaluating the Perron-Frobenius generator on the constant density `1` gives `-vecDiv v x`. -/
@[simp] theorem pfGenerator_const_one
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    pfGenerator v (fun _ ↦ 1) x = -vecDiv v x := by
  simp [pfGenerator_def]

/-- Evaluating the Perron-Frobenius generator on the `j`-th coordinate projection. -/
theorem pfGenerator_coord (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    pfGenerator v (fun y ↦ y j) x = -(vecDiv v x * x j + v x j) := by
  rw [pfGenerator_eq_neg_vecDiv_add_koopmanGenerator, koopmanGenerator_coord]

end GeneratorAlgebra

/-! ### Operator Exponentials and Commuting Flow Factorization -/

section ExponentialsAndFlows

/-- Power-series representation of `NormedSpace.exp (t • A)` for a bounded linear operator `A` on
a real Banach space: $\exp(t A) = \sum_{k=0}^{\infty} \frac{t^k}{k!} A^k$. -/
theorem hasSum_exp_smul_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (t : ℝ) :
    HasSum (fun k : ℕ ↦ (t ^ k / (k ! : ℝ)) • A ^ k) (NormedSpace.exp (t • A)) := by
  refine (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)).congr_fun fun k ↦ ?_
  rw [smul_pow, smul_smul, div_eq_inv_mul]

/-- Factorization of the operator exponential $\exp(t(A_1 + A_2)) = \exp(t A_1) \circ \exp(t A_2)$
for commuting bounded linear operators on a real Banach space. -/
theorem exp_smul_add_eq_comp_of_commute {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A₁ A₂ : E →L[ℝ] E} (hcomm : Commute A₁ A₂) (t : ℝ) :
    NormedSpace.exp (t • (A₁ + A₂)) =
      (NormedSpace.exp (t • A₁)).comp (NormedSpace.exp (t • A₂)) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  rw [smul_add, NormedSpace.exp_add_of_commute ((hcomm.smul_left t).smul_right t),
    ContinuousLinearMap.mul_def]

/-- Factorization of the operator exponential under composition commutativity
`A₁.comp A₂ = A₂.comp A₁`. -/
theorem exp_smul_add_eq_comp_of_comp_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A₁ A₂ : E →L[ℝ] E} (hcomm : A₁.comp A₂ = A₂.comp A₁) (t : ℝ) :
    NormedSpace.exp (t • (A₁ + A₂)) =
      (NormedSpace.exp (t • A₁)).comp (NormedSpace.exp (t • A₂)) :=
  exp_smul_add_eq_comp_of_commute hcomm t

variable {n : ℕ}

/-- Flow factorization for the sum of two globally Lipschitz `C¹` vector fields with vanishing
Lie bracket: $\Phi_{g+h}^t(x) = \Phi_g^t(\Phi_h^t(x))$. -/
theorem flowOfLipschitz_add_eq_comp_of_lieBracket_eq_zero {K₁ K₂ : NNReal}
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LipschitzWith K₁ g) (hh_lip : LipschitzWith K₂ h)
    (hg_s : ContDiff ℝ 1 g) (hh_s : ContDiff ℝ 1 h)
    (hbr : VectorField.lieBracket ℝ g h = 0) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.flowOfLipschitz (g + h) (hg_lip.add hh_lip) t x =
      TauCeti.flowOfLipschitz g hg_lip t (TauCeti.flowOfLipschitz h hh_lip t x) := by
  let F : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    Function.uncurry (TauCeti.flowOfLipschitz g hg_lip)
  have hF_diff : Differentiable ℝ F :=
    (TauCeti.contDiff_flowOfLipschitz 0 g hg_lip (by simpa using hg_s)).differentiable
      one_ne_zero
  have hγ : ∀ s : ℝ, HasDerivAt
      (fun u ↦ TauCeti.flowOfLipschitz g hg_lip u (TauCeti.flowOfLipschitz h hh_lip u x))
      ((g + h) (TauCeti.flowOfLipschitz g hg_lip s (TauCeti.flowOfLipschitz h hh_lip s x))) s := by
    intro s
    let y := TauCeti.flowOfLipschitz h hh_lip s x
    let L := fderiv ℝ F (s, y)
    have hL : HasFDerivAt F L (s, y) := (hF_diff (s, y)).hasFDerivAt
    have h1' := hL.comp_hasDerivAt s
      (by simpa using (hasDerivAt_id s).prodMk (hasDerivAt_const s y) :
        HasDerivAt (fun u : ℝ ↦ (u, y)) (1, (0 : EuclideanSpace ℝ (Fin n))) s)
    change HasDerivAt (fun u ↦ TauCeti.flowOfLipschitz g hg_lip u y) (L (1, 0)) s at h1'
    have hL1 : L (1, 0) = g (TauCeti.flowOfLipschitz g hg_lip s y) :=
      h1'.unique (TauCeti.hasDerivAt_flowOfLipschitz hg_lip y s)
    have h2' := hL.comp y ((hasFDerivAt_const s y).prodMk (hasFDerivAt_id y))
    change HasFDerivAt (TauCeti.flowOfLipschitz g hg_lip s)
      (L.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))) y at h2'
    have hL2 : L (0, h y) = fderiv ℝ (TauCeti.flowOfLipschitz g hg_lip s) y (h y) := by
      simpa using DFunLike.congr_fun
        (h2'.unique ((TauCeti.differentiable_flowOfLipschitz_apply hg_lip hg_s s y).hasFDerivAt))
        (h y)
    have hpair' := hL.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (TauCeti.hasDerivAt_flowOfLipschitz hh_lip x s))
    change HasDerivAt
      (fun u ↦ TauCeti.flowOfLipschitz g hg_lip u (TauCeti.flowOfLipschitz h hh_lip u x))
      (L (1, h y)) s at hpair'
    refine hpair'.congr_deriv ?_
    have hsplit : L (1, h y) = L ((1, 0) + (0, h y)) := by congr 1; ext <;> simp
    rw [hsplit, map_add, hL1, hL2,
      TauCeti.fderiv_flowOfLipschitz_apply_of_lieBracket_eq_zero hg_lip hg_s
        (hh_s.differentiable one_ne_zero) hbr s y]; rfl
  simpa [Flow.map_zero_apply] using
    (TauCeti.eq_flowOfLipschitz (v := g + h) (hg_lip.add hh_lip) hγ t).symm

/-- Commutativity of Perron-Frobenius operators for globally Lipschitz `C¹` vector fields with
vanishing Lie bracket: $P_g^s P_h^t \rho = P_h^t P_g^s \rho$. -/
theorem pfDensity_flowOfLipschitz_comm {K₁ K₂ : NNReal}
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LipschitzWith K₁ g) (hh_lip : LipschitzWith K₂ h)
    (hg_s : ContDiff ℝ 1 g) (hh_s : ContDiff ℝ 1 h)
    (hbr : VectorField.lieBracket ℝ g h = 0) (s t : ℝ)
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pfDensity (TauCeti.flowOfLipschitz g hg_lip) s
        (pfDensity (TauCeti.flowOfLipschitz h hh_lip) t ρ) x =
      pfDensity (TauCeti.flowOfLipschitz h hh_lip) t
        (pfDensity (TauCeti.flowOfLipschitz g hg_lip) s ρ) x := by
  have hdg := TauCeti.differentiable_flowOfLipschitz_apply hg_lip hg_s
  have hdh := TauCeti.differentiable_flowOfLipschitz_apply hh_lip hh_s
  have hfg : TauCeti.flowOfLipschitz h hh_lip (-t) ∘ TauCeti.flowOfLipschitz g hg_lip (-s) =
      TauCeti.flowOfLipschitz g hg_lip (-s) ∘ TauCeti.flowOfLipschitz h hh_lip (-t) :=
    funext fun y ↦ (TauCeti.flowOfLipschitz_comm_of_lieBracket_eq_zero hg_lip hg_s hh_lip
      (hh_s.differentiable one_ne_zero) hbr (-s) (-t) y).symm
  rw [pfDensity_comp_flow hdg hdh s t ρ x, pfDensity_comp_flow hdh hdg t s ρ x, hfg]

/-- Factorization of the Perron-Frobenius operator for `g + h` when `[g, h] = 0`:
$P_{g+h}^t \rho = P_g^t P_h^t \rho$. -/
theorem pfDensity_flowOfLipschitz_add_eq_comp {K₁ K₂ : NNReal}
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LipschitzWith K₁ g) (hh_lip : LipschitzWith K₂ h)
    (hg_s : ContDiff ℝ 1 g) (hh_s : ContDiff ℝ 1 h)
    (hbr : VectorField.lieBracket ℝ g h = 0) (t : ℝ)
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pfDensity (TauCeti.flowOfLipschitz (g + h) (hg_lip.add hh_lip)) t ρ x =
      pfDensity (TauCeti.flowOfLipschitz g hg_lip) t
        (pfDensity (TauCeti.flowOfLipschitz h hh_lip) t ρ) x := by
  have hdg := TauCeti.differentiable_flowOfLipschitz_apply hg_lip hg_s
  have hdh := TauCeti.differentiable_flowOfLipschitz_apply hh_lip hh_s
  have hfun : TauCeti.flowOfLipschitz (g + h) (hg_lip.add hh_lip) (-t) =
      TauCeti.flowOfLipschitz h hh_lip (-t) ∘ TauCeti.flowOfLipschitz g hg_lip (-t) :=
    funext fun y ↦ by
      rw [flowOfLipschitz_add_eq_comp_of_lieBracket_eq_zero hg_lip hh_lip hg_s hh_s hbr (-t) y,
        TauCeti.flowOfLipschitz_comm_of_lieBracket_eq_zero hg_lip hg_s hh_lip
          (hh_s.differentiable one_ne_zero) hbr (-t) (-t) y, Function.comp_apply]
  rw [pfDensity_comp_flow hdg hdh t t ρ x, pfDensity_def, hfun]

/-- Commutativity of Koopman composition operators for globally Lipschitz `C¹` vector fields with
vanishing Lie bracket: $K_g^s K_h^t \theta = K_h^t K_g^s \theta$. -/
theorem koopmanDensity_flowOfLipschitz_comm {K₁ K₂ : NNReal}
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LipschitzWith K₁ g) (hh_lip : LipschitzWith K₂ h)
    (hg_s : ContDiff ℝ 1 g) (hh_s : ContDiff ℝ 1 h)
    (hbr : VectorField.lieBracket ℝ g h = 0) (s t : ℝ)
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    koopmanDensity (TauCeti.flowOfLipschitz g hg_lip) s
        (koopmanDensity (TauCeti.flowOfLipschitz h hh_lip) t θ) x =
      koopmanDensity (TauCeti.flowOfLipschitz h hh_lip) t
        (koopmanDensity (TauCeti.flowOfLipschitz g hg_lip) s θ) x := by
  simp only [koopmanDensity_apply]
  rw [TauCeti.flowOfLipschitz_comm_of_lieBracket_eq_zero hg_lip hg_s hh_lip
    (hh_s.differentiable one_ne_zero) hbr s t x]

/-- Factorization of the Koopman composition operator for `g + h` when `[g, h] = 0`:
$K_{g+h}^t \theta = K_g^t K_h^t \theta$. -/
theorem koopmanDensity_flowOfLipschitz_add_eq_comp {K₁ K₂ : NNReal}
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LipschitzWith K₁ g) (hh_lip : LipschitzWith K₂ h)
    (hg_s : ContDiff ℝ 1 g) (hh_s : ContDiff ℝ 1 h)
    (hbr : VectorField.lieBracket ℝ g h = 0) (t : ℝ)
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    koopmanDensity (TauCeti.flowOfLipschitz (g + h) (hg_lip.add hh_lip)) t θ x =
      koopmanDensity (TauCeti.flowOfLipschitz g hg_lip) t
        (koopmanDensity (TauCeti.flowOfLipschitz h hh_lip) t θ) x := by
  simp only [koopmanDensity_apply]
  rw [flowOfLipschitz_add_eq_comp_of_lieBracket_eq_zero hg_lip hh_lip hg_s hh_s hbr t x,
    TauCeti.flowOfLipschitz_comm_of_lieBracket_eq_zero hg_lip hg_s hh_lip
      (hh_s.differentiable one_ne_zero) hbr t t x]

/-- Reversed-order Koopman factorization for `g + h` when `[g, h] = 0`:
$K_{g+h}^t \theta = K_h^t K_g^t \theta$. -/
theorem koopmanDensity_flowOfLipschitz_add_eq_comp_symm {K₁ K₂ : NNReal}
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LipschitzWith K₁ g) (hh_lip : LipschitzWith K₂ h)
    (hg_s : ContDiff ℝ 1 g) (hh_s : ContDiff ℝ 1 h)
    (hbr : VectorField.lieBracket ℝ g h = 0) (t : ℝ)
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    koopmanDensity (TauCeti.flowOfLipschitz (g + h) (hg_lip.add hh_lip)) t θ x =
      koopmanDensity (TauCeti.flowOfLipschitz h hh_lip) t
        (koopmanDensity (TauCeti.flowOfLipschitz g hg_lip) t θ) x := by
  rw [koopmanDensity_flowOfLipschitz_add_eq_comp hg_lip hh_lip hg_s hh_s hbr t θ x,
    koopmanDensity_flowOfLipschitz_comm hg_lip hh_lip hg_s hh_s hbr t t θ x]

end ExponentialsAndFlows

/-! ### Definition and Algebraic Properties of Generator Commutators -/

section GeneratorCommutators

variable {n : ℕ}

/-- Commutator $[\mathcal{A}_g, \mathcal{A}_h]\rho = \mathcal{A}_g(\mathcal{A}_h \rho) -
\mathcal{A}_h(\mathcal{A}_g \rho)$ of two Perron-Frobenius infinitesimal generators. -/
def pfGeneratorCommutator (g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  pfGenerator g (pfGenerator h ρ) x - pfGenerator h (pfGenerator g ρ) x

/-- Definitional unfolding of `pfGeneratorCommutator`. -/
lemma pfGeneratorCommutator_def (g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pfGeneratorCommutator g h ρ x =
      pfGenerator g (pfGenerator h ρ) x - pfGenerator h (pfGenerator g ρ) x := rfl

/-- Pointwise evaluation of `pfGeneratorCommutator`. -/
@[simp, grind =] lemma pfGeneratorCommutator_apply
    (g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pfGeneratorCommutator g h ρ x =
      pfGenerator g (pfGenerator h ρ) x - pfGenerator h (pfGenerator g ρ) x := rfl

/-- Commutator $[\mathcal{C}_g, \mathcal{C}_h]\theta = \mathcal{C}_g(\mathcal{C}_h \theta) -
\mathcal{C}_h(\mathcal{C}_g \theta)$ of two Koopman infinitesimal generators. -/
def koopmanGeneratorCommutator (g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  koopmanGenerator g (koopmanGenerator h θ) x - koopmanGenerator h (koopmanGenerator g θ) x

/-- Definitional unfolding of `koopmanGeneratorCommutator`. -/
lemma koopmanGeneratorCommutator_def (g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    koopmanGeneratorCommutator g h θ x =
      koopmanGenerator g (koopmanGenerator h θ) x -
        koopmanGenerator h (koopmanGenerator g θ) x := rfl

/-- Pointwise evaluation of `koopmanGeneratorCommutator`. -/
@[simp, grind =] lemma koopmanGeneratorCommutator_apply
    (g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    koopmanGeneratorCommutator g h θ x =
      koopmanGenerator g (koopmanGenerator h θ) x -
        koopmanGenerator h (koopmanGenerator g θ) x := rfl

/-- Antisymmetry of `pfGeneratorCommutator` in the two vector fields. -/
theorem pfGeneratorCommutator_swap (g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pfGeneratorCommutator g h ρ x = -pfGeneratorCommutator h g ρ x := by
  simp only [pfGeneratorCommutator_def]; ring

/-- Antisymmetry of `koopmanGeneratorCommutator` in the two vector fields. -/
theorem koopmanGeneratorCommutator_swap
    (g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    koopmanGeneratorCommutator g h θ x = -koopmanGeneratorCommutator h g θ x := by
  simp only [koopmanGeneratorCommutator_def]; ring

/-- The Perron-Frobenius generator commutator of a vector field with itself vanishes. -/
theorem pfGeneratorCommutator_self
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pfGeneratorCommutator g g ρ x = 0 := sub_self _

/-- The Koopman generator commutator of a vector field with itself vanishes. -/
theorem koopmanGeneratorCommutator_self
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    koopmanGeneratorCommutator g g θ x = 0 := sub_self _

/-- Additivity of `pfGeneratorCommutator` in the density argument. -/
theorem pfGeneratorCommutator_add_density
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ₁ ρ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) (hρ₁ : ContDiff ℝ 2 ρ₁) (hρ₂ : ContDiff ℝ 2 ρ₂)
    (x : EuclideanSpace ℝ (Fin n)) :
    pfGeneratorCommutator g h (fun y ↦ ρ₁ y + ρ₂ y) x =
      pfGeneratorCommutator g h ρ₁ x + pfGeneratorCommutator g h ρ₂ x := by
  have hfun (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
      pfGenerator f (fun y ↦ ρ₁ y + ρ₂ y) = fun y ↦ pfGenerator f ρ₁ y + pfGenerator f ρ₂ y :=
    funext fun y ↦ pfGenerator_add f
      ((hρ₁.differentiable (by norm_num)) y) ((hρ₂.differentiable (by norm_num)) y)
  simp only [pfGeneratorCommutator_def, hfun h, hfun g,
    pfGenerator_add g (((contDiff_pfGenerator (m := 1) hh hρ₁).differentiable one_ne_zero) x)
      (((contDiff_pfGenerator (m := 1) hh hρ₂).differentiable one_ne_zero) x),
    pfGenerator_add h (((contDiff_pfGenerator (m := 1) hg hρ₁).differentiable one_ne_zero) x)
      (((contDiff_pfGenerator (m := 1) hg hρ₂).differentiable one_ne_zero) x)]; ring

/-- Scalar homogeneity of `pfGeneratorCommutator` in the density argument. -/
theorem pfGeneratorCommutator_smul_density
    (g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : ℝ) (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pfGeneratorCommutator g h (fun y ↦ c * ρ y) x = c * pfGeneratorCommutator g h ρ x := by
  have hfun (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
      pfGenerator f (fun y ↦ c * ρ y) = fun y ↦ c * pfGenerator f ρ y :=
    funext fun y ↦ pfGenerator_smul f c ρ y
  simp only [pfGeneratorCommutator_def, hfun h, hfun g, pfGenerator_smul]; ring

/-- Additivity of `koopmanGeneratorCommutator` in the observable argument. -/
theorem koopmanGeneratorCommutator_add_obs
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {θ₁ θ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h) (hθ₁ : ContDiff ℝ 2 θ₁) (hθ₂ : ContDiff ℝ 2 θ₂)
    (x : EuclideanSpace ℝ (Fin n)) :
    koopmanGeneratorCommutator g h (fun y ↦ θ₁ y + θ₂ y) x =
      koopmanGeneratorCommutator g h θ₁ x + koopmanGeneratorCommutator g h θ₂ x := by
  have hfun (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
      koopmanGenerator f (fun y ↦ θ₁ y + θ₂ y) =
        fun y ↦ koopmanGenerator f θ₁ y + koopmanGenerator f θ₂ y :=
    funext fun y ↦ koopmanGenerator_add f
      ((hθ₁.differentiable (by norm_num)) y) ((hθ₂.differentiable (by norm_num)) y)
  simp only [koopmanGeneratorCommutator_def, hfun h, hfun g,
    koopmanGenerator_add g
      (((contDiff_koopmanGenerator (m := 1) hh hθ₁).differentiable one_ne_zero) x)
      (((contDiff_koopmanGenerator (m := 1) hh hθ₂).differentiable one_ne_zero) x),
    koopmanGenerator_add h
      (((contDiff_koopmanGenerator (m := 1) hg hθ₁).differentiable one_ne_zero) x)
      (((contDiff_koopmanGenerator (m := 1) hg hθ₂).differentiable one_ne_zero) x)]; ring

/-- Scalar homogeneity of `koopmanGeneratorCommutator` in the observable argument. -/
theorem koopmanGeneratorCommutator_smul_obs
    (g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : ℝ) (θ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    koopmanGeneratorCommutator g h (fun y ↦ c * θ y) x =
      c * koopmanGeneratorCommutator g h θ x := by
  have hfun (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
      koopmanGenerator f (fun y ↦ c * θ y) = fun y ↦ c * koopmanGenerator f θ y :=
    funext fun y ↦ koopmanGenerator_smul f c θ y
  simp only [koopmanGeneratorCommutator_def, hfun h, hfun g, koopmanGenerator_smul]; ring

end GeneratorCommutators

/-! ### Lie Bracket Identities, Repaired PF Commutator, and Nested Brackets -/

section LieBracketAndErratum

variable {n : ℕ}

/-- Coordinate expansion of the vector-field Lie bracket:
$[g, h]_j(x) = \sum_{i} \left(g_i(x)\,\partial_{x_i} h_j(x) - h_i(x)\,\partial_{x_i} g_j(x)\right)$.
-/
theorem lieBracket_apply_coord
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) (j : Fin n) :
    VectorField.lieBracket ℝ g h x j =
      ∑ i : Fin n,
        (g x i * coordDeriv i (fun y ↦ h y j) x -
          h x i * coordDeriv i (fun y ↦ g y j) x) := by
  rw [VectorField.lieBracket_eq, PiLp.sub_apply,
    fderiv_apply_eq_sum_coordDeriv h x (g x), fderiv_apply_eq_sum_coordDeriv g x (h x),
    WithLp.ofLp_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
    coordDeriv_component hh i j, coordDeriv_component hg i j, coordDeriv_def, coordDeriv_def]

/-- Commutator identity for the Koopman infinitesimal generator:
$[\mathcal{C}_g, \mathcal{C}_h]\theta = \mathcal{C}_{[g, h]}\theta$. -/
theorem koopmanGeneratorCommutator_eq
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h) (hθ : ContDiff ℝ 2 θ)
    (x : EuclideanSpace ℝ (Fin n)) :
    koopmanGeneratorCommutator g h θ x =
      koopmanGenerator (VectorField.lieBracket ℝ g h) θ x := by
  have hθ' : koopmanGenerator h θ = fun y ↦ fderiv ℝ θ y (h y) :=
    funext fun y ↦ koopmanGenerator_eq_fderiv h θ y
  have hθ'' : koopmanGenerator g θ = fun y ↦ fderiv ℝ θ y (g y) :=
    funext fun y ↦ koopmanGenerator_eq_fderiv g θ y
  rw [koopmanGeneratorCommutator_def, koopmanGenerator_eq_fderiv g (koopmanGenerator h θ) x,
    koopmanGenerator_eq_fderiv h (koopmanGenerator g θ) x,
    koopmanGenerator_eq_fderiv (VectorField.lieBracket ℝ g h) θ x, hθ', hθ'']
  exact (VectorField.fderiv_apply_lieBracket (hθ.contDiffAt) (by simp)
    ((hg.differentiable one_ne_zero) x) ((hh.differentiable one_ne_zero) x)).symm

private lemma sum_mul_coordDeriv_vecDiv
    {v w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hw : ContDiff ℝ 2 w) (x : EuclideanSpace ℝ (Fin n)) :
    (∑ j : Fin n, ∑ i : Fin n, v x i * coordDeriv j (coordDeriv i (fun z ↦ w z j)) x) =
      ∑ i : Fin n, v x i * coordDeriv i (vecDiv w) x := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum]; congr 1
  have hfun : vecDiv w = fun y ↦ ∑ j : Fin n, coordDeriv j (fun z ↦ w z j) y :=
    funext fun y ↦ vecDiv_def w y
  rw [hfun, coordDeriv_sum Finset.univ (fun j _ ↦
    ((contDiff_coordDeriv (m := 1) (contDiff_coord hw j) j).differentiable one_ne_zero) x) i]
  exact Finset.sum_congr rfl fun j _ ↦ coordDeriv_comm (contDiff_coord hw j) j i x

/-- Divergence of the Lie bracket of two `C²` vector fields:
$\nabla \cdot [g, h] = g \cdot \nabla(\nabla \cdot h) - h \cdot \nabla(\nabla \cdot g)$. -/
theorem vecDiv_lieBracket_eq
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) (x : EuclideanSpace ℝ (Fin n)) :
    vecDiv (VectorField.lieBracket ℝ g h) x =
      (∑ i : Fin n, g x i * coordDeriv i (vecDiv h) x) -
        (∑ i : Fin n, h x i * coordDeriv i (vecDiv g) x) := by
  have hg1 := hg.differentiable (by norm_num); have hh1 := hh.differentiable (by norm_num)
  have hgj_d1 : ∀ j, Differentiable ℝ (fun y ↦ g y j) := fun j ↦
    (contDiff_coord hg j).differentiable (by norm_num)
  have hhj_d1 : ∀ j, Differentiable ℝ (fun y ↦ h y j) := fun j ↦
    (contDiff_coord hh j).differentiable (by norm_num)
  have hdg_d1 : ∀ i j, Differentiable ℝ (coordDeriv i (fun y ↦ g y j)) := fun i j ↦
    (contDiff_coordDeriv (m := 1) (contDiff_coord hg j) i).differentiable one_ne_zero
  have hdh_d1 : ∀ i j, Differentiable ℝ (coordDeriv i (fun y ↦ h y j)) := fun i j ↦
    (contDiff_coordDeriv (m := 1) (contDiff_coord hh j) i).differentiable one_ne_zero
  rw [vecDiv_def]
  have hstep : ∑ j : Fin n, coordDeriv j (fun y ↦ VectorField.lieBracket ℝ g h y j) x =
      ∑ j : Fin n, ∑ i : Fin n,
        ((coordDeriv j (fun y ↦ g y i) x * coordDeriv i (fun z ↦ h z j) x +
            g x i * coordDeriv j (coordDeriv i (fun z ↦ h z j)) x) -
          (coordDeriv j (fun y ↦ h y i) x * coordDeriv i (fun z ↦ g z j) x +
            h x i * coordDeriv j (coordDeriv i (fun z ↦ g z j)) x)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfun : (fun y ↦ VectorField.lieBracket ℝ g h y j) = fun y ↦ ∑ i : Fin n,
        (g y i * coordDeriv i (fun z ↦ h z j) y - h y i * coordDeriv i (fun z ↦ g z j) y) :=
      funext fun y ↦ lieBracket_apply_coord (hg1 y) (hh1 y) j
    rw [hfun, coordDeriv_sum Finset.univ (fun i _ ↦
      ((hgj_d1 i x).fun_mul (hdh_d1 i j x)).fun_sub ((hhj_d1 i x).fun_mul (hdg_d1 i j x))) j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coordDeriv_sub ((hgj_d1 i x).fun_mul (hdh_d1 i j x))
        ((hhj_d1 i x).fun_mul (hdg_d1 i j x)) j,
      coordDeriv_mul (hgj_d1 i x) (hdh_d1 i j x) j,
      coordDeriv_mul (hhj_d1 i x) (hdg_d1 i j x) j]
  have hcross : ∑ j : Fin n, ∑ i : Fin n,
      coordDeriv j (fun y ↦ h y i) x * coordDeriv i (fun z ↦ g z j) x =
      ∑ j : Fin n, ∑ i : Fin n,
        coordDeriv j (fun y ↦ g y i) x * coordDeriv i (fun z ↦ h z j) x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hstep]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hcross,
    sum_mul_coordDeriv_vecDiv hh x, sum_mul_coordDeriv_vecDiv hg x]; ring

/-- The Lie bracket of two divergence-free `C²` vector fields is divergence-free. -/
theorem isDivFree_lieBracket
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) (hg_div : IsDivFree g) (hh_div : IsDivFree h) :
    IsDivFree (VectorField.lieBracket ℝ g h) := by
  refine ⟨(hg.lieBracket_vectorField (m := 1) (n := 2) hh (by norm_num)).differentiable
    one_ne_zero, fun x ↦ ?_⟩
  rw [vecDiv_lieBracket_eq hg hh x]
  have hdh : vecDiv h = 0 := funext hh_div.2
  have hdg : vecDiv g = 0 := funext hg_div.2
  simp [hdh, hdg]

/-- The Perron-Frobenius commutator formula as stated in the source without the divergence
correction $(\nabla \cdot [g, h])\rho$. -/
def pfGeneratorCommutator_stated (g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  koopmanGenerator (VectorField.lieBracket ℝ g h) ρ x

/-- Definitional unfolding of `pfGeneratorCommutator_stated`. -/
lemma pfGeneratorCommutator_stated_def (g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pfGeneratorCommutator_stated g h ρ x =
      koopmanGenerator (VectorField.lieBracket ℝ g h) ρ x := rfl

/-- Pointwise evaluation of `pfGeneratorCommutator_stated`. -/
@[simp, grind =] lemma pfGeneratorCommutator_stated_apply
    (g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pfGeneratorCommutator_stated g h ρ x =
      koopmanGenerator (VectorField.lieBracket ℝ g h) ρ x := rfl

private lemma pfGenerator_pfGenerator_eq
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : ContDiff ℝ 2 h) (hρ : ContDiff ℝ 2 ρ) (x : EuclideanSpace ℝ (Fin n)) :
    pfGenerator g (pfGenerator h ρ) x =
      vecDiv g x * vecDiv h x * ρ x + koopmanGenerator g (vecDiv h) x * ρ x +
        vecDiv h x * koopmanGenerator g ρ x + vecDiv g x * koopmanGenerator h ρ x +
        koopmanGenerator g (koopmanGenerator h ρ) x := by
  have hdh_d1 := ((contDiff_vecDiv (m := 1) hh).differentiable one_ne_zero) x
  have hρ_d1 := (hρ.differentiable (by norm_num)) x
  have hkh_d1 := ((contDiff_koopmanGenerator (m := 1) (hh.of_le one_le_two) hρ).differentiable
    one_ne_zero) x
  have hfun : pfGenerator h ρ =
      fun y ↦ (-1 : ℝ) * (vecDiv h y * ρ y + koopmanGenerator h ρ y) :=
    funext fun y ↦ by rw [pfGenerator_eq_neg_vecDiv_add_koopmanGenerator]; ring
  rw [hfun, pfGenerator_smul, pfGenerator_add g (hdh_d1.fun_mul hρ_d1) hkh_d1,
    pfGenerator_eq_neg_vecDiv_add_koopmanGenerator g (fun y ↦ vecDiv h y * ρ y) x,
    pfGenerator_eq_neg_vecDiv_add_koopmanGenerator g (koopmanGenerator h ρ) x,
    koopmanGenerator_mul g hdh_d1 hρ_d1]
  ring

/-- Repaired exact formula for the commutator of two Perron-Frobenius generators:
$[\mathcal{A}_g, \mathcal{A}_h]\rho = (\nabla \cdot [g, h])\rho + [g, h] \cdot \nabla\rho$. -/
theorem pfGeneratorCommutator_eq
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) (hρ : ContDiff ℝ 2 ρ)
    (x : EuclideanSpace ℝ (Fin n)) :
    pfGeneratorCommutator g h ρ x =
      vecDiv (VectorField.lieBracket ℝ g h) x * ρ x +
        koopmanGenerator (VectorField.lieBracket ℝ g h) ρ x := by
  rw [pfGeneratorCommutator_def, pfGenerator_pfGenerator_eq hh hρ x,
    pfGenerator_pfGenerator_eq hg hρ x]
  have hk_diff : koopmanGenerator g (vecDiv h) x - koopmanGenerator h (vecDiv g) x =
      vecDiv (VectorField.lieBracket ℝ g h) x := by
    rw [vecDiv_lieBracket_eq hg hh x, koopmanGenerator_def, koopmanGenerator_def]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hkc : koopmanGenerator g (koopmanGenerator h ρ) x -
      koopmanGenerator h (koopmanGenerator g ρ) x =
      koopmanGenerator (VectorField.lieBracket ℝ g h) ρ x := by
    rw [← koopmanGeneratorCommutator_def,
      koopmanGeneratorCommutator_eq (hg.of_le one_le_two) (hh.of_le one_le_two) hρ x]
  rw [← hk_diff, ← hkc]; ring

/-- Negative-generator form of the Perron-Frobenius commutator identity:
$[\mathcal{A}_g, \mathcal{A}_h]\rho = -\mathcal{A}_{[g, h]}\rho$. -/
theorem pfGeneratorCommutator_eq_neg_pfGenerator_lieBracket
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) (hρ : ContDiff ℝ 2 ρ)
    (x : EuclideanSpace ℝ (Fin n)) :
    pfGeneratorCommutator g h ρ x = -pfGenerator (VectorField.lieBracket ℝ g h) ρ x := by
  rw [pfGeneratorCommutator_eq hg hh hρ x,
    pfGenerator_eq_neg_vecDiv_add_koopmanGenerator (VectorField.lieBracket ℝ g h) ρ x, neg_neg]

/-- When both vector fields are divergence-free, the Perron-Frobenius generator commutator reduces
to $[g, h] \cdot \nabla\rho$. -/
theorem pfGeneratorCommutator_eq_of_isDivFree
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) (hρ : ContDiff ℝ 2 ρ)
    (hg_div : IsDivFree g) (hh_div : IsDivFree h) (x : EuclideanSpace ℝ (Fin n)) :
    pfGeneratorCommutator g h ρ x = koopmanGenerator (VectorField.lieBracket ℝ g h) ρ x := by
  rw [pfGeneratorCommutator_eq hg hh hρ x, (isDivFree_lieBracket hg hh hg_div hh_div).2 x,
    zero_mul, zero_add]

/-- Generator-commutation form of the Koopman flow factorization theorem. -/
theorem koopmanDensity_flowOfLipschitz_add_of_commute_koopmanGenerator {K₁ K₂ : NNReal}
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LipschitzWith K₁ g) (hh_lip : LipschitzWith K₂ h)
    (hg_s : ContDiff ℝ 1 g) (hh_s : ContDiff ℝ 1 h)
    (hcomm : ∀ θ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 2 θ → ∀ x,
      koopmanGenerator g (koopmanGenerator h θ) x =
        koopmanGenerator h (koopmanGenerator g θ) x)
    (t : ℝ) (θ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    koopmanDensity (TauCeti.flowOfLipschitz (g + h) (hg_lip.add hh_lip)) t θ x =
      koopmanDensity (TauCeti.flowOfLipschitz g hg_lip) t
        (koopmanDensity (TauCeti.flowOfLipschitz h hh_lip) t θ) x := by
  have hbr : VectorField.lieBracket ℝ g h = 0 := by
    ext y j
    have hc := hcomm (fun z ↦ z j) ((contDiff_proj_coord j).of_le le_top) y
    have h0 : koopmanGeneratorCommutator g h (fun z ↦ z j) y = 0 := sub_eq_zero.mpr hc
    rwa [koopmanGeneratorCommutator_eq hg_s hh_s ((contDiff_proj_coord j).of_le le_top) y,
      koopmanGenerator_coord] at h0
  exact koopmanDensity_flowOfLipschitz_add_eq_comp hg_lip hh_lip hg_s hh_s hbr t θ x

/-- Generator-commutation form of the Perron-Frobenius flow factorization theorem. -/
theorem pfDensity_flowOfLipschitz_add_of_commute_pfGenerator {K₁ K₂ : NNReal}
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LipschitzWith K₁ g) (hh_lip : LipschitzWith K₂ h)
    (hg_s : ContDiff ℝ 2 g) (hh_s : ContDiff ℝ 2 h)
    (hcomm : ∀ ρ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 2 ρ → ∀ x,
      pfGenerator g (pfGenerator h ρ) x = pfGenerator h (pfGenerator g ρ) x)
    (t : ℝ) (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pfDensity (TauCeti.flowOfLipschitz (g + h) (hg_lip.add hh_lip)) t ρ x =
      pfDensity (TauCeti.flowOfLipschitz g hg_lip) t
        (pfDensity (TauCeti.flowOfLipschitz h hh_lip) t ρ) x := by
  have hbr : VectorField.lieBracket ℝ g h = 0 := by
    ext y j
    have h1 : pfGeneratorCommutator g h (fun _ ↦ 1) y = 0 :=
      sub_eq_zero.mpr (hcomm (fun _ ↦ 1) contDiff_const y)
    rw [pfGeneratorCommutator_eq_neg_pfGenerator_lieBracket hg_s hh_s contDiff_const y,
      pfGenerator_const_one, neg_neg] at h1
    have h2 : pfGeneratorCommutator g h (fun z ↦ z j) y = 0 :=
      sub_eq_zero.mpr (hcomm (fun z ↦ z j) ((contDiff_proj_coord j).of_le le_top) y)
    rwa [pfGeneratorCommutator_eq_neg_pfGenerator_lieBracket hg_s hh_s
      ((contDiff_proj_coord j).of_le le_top) y, pfGenerator_coord,
      h1, zero_mul, zero_add, neg_neg] at h2
  exact pfDensity_flowOfLipschitz_add_eq_comp hg_lip hh_lip
    (hg_s.of_le one_le_two) (hh_s.of_le one_le_two) hbr t ρ x

/-! #### Source Erratum Counterexample for the Perron-Frobenius Generator Commutator -/

private noncomputable def erratumCommG (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![x 0]

private noncomputable def erratumCommH (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(x 0) ^ 2]

private noncomputable def erratumCommRho (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.exp (-(x 0) ^ 2)

private lemma erratumCommG_contDiff : ContDiff ℝ ⊤ erratumCommG :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.contDiff.comp <| by
    rw [contDiff_pi]; intro i; fin_cases i; exact contDiff_proj_coord 0

private lemma erratumCommH_contDiff : ContDiff ℝ ⊤ erratumCommH :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.contDiff.comp <| by
    rw [contDiff_pi]; intro i; fin_cases i; exact (contDiff_proj_coord 0).pow 2

private lemma erratumCommRho_contDiff : ContDiff ℝ ⊤ erratumCommRho :=
  (((contDiff_proj_coord 0).pow 2).neg).exp

private lemma erratumCommRho_integrable : Integrable erratumCommRho volume := by
  have h1 : Integrable ((fun t : ℝ ↦ Real.exp (-(1 : ℝ) * t ^ 2)) ∘
      MeasurableEquiv.funUnique (Fin 1) ℝ) volume :=
    ((volume_preserving_funUnique (Fin 1) ℝ).integrable_comp_emb
      (g := fun t : ℝ ↦ Real.exp (-(1 : ℝ) * t ^ 2))
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding).mpr
      (integrable_exp_neg_mul_sq one_pos)
  exact ((PiLp.volume_preserving_ofLp (Fin 1)).integrable_comp_emb
    (g := fun y : Fin 1 → ℝ ↦ Real.exp (-(y 0) ^ 2))
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.measurableEmbedding).mpr
    (by simpa [Function.comp_def, one_mul] using h1)

private lemma coordDeriv_erratumCommH (x : EuclideanSpace ℝ (Fin 1)) :
    coordDeriv 0 (fun y ↦ erratumCommH y 0) x = 2 * x 0 := by
  refine coordDeriv_eq_deriv
    ((contDiff_coord erratumCommH_contDiff 0).differentiable (by norm_num) x) ?_
  simpa [erratumCommH, PiLp.single_apply] using ((hasDerivAt_id 0).const_add (x 0)).fun_pow 2

private lemma coordDeriv_erratumCommRho (x : EuclideanSpace ℝ (Fin 1)) :
    coordDeriv 0 erratumCommRho x = -(2 * x 0) * Real.exp (-(x 0) ^ 2) := by
  refine coordDeriv_eq_deriv (erratumCommRho_contDiff.differentiable (by norm_num) x) ?_
  simpa [erratumCommRho, PiLp.single_apply, mul_comm] using
    ((((hasDerivAt_id 0).const_add (x 0)).fun_pow 2).fun_neg).exp

/-- **Erratum counterexample**: on `EuclideanSpace ℝ (Fin 1)`, the smooth vector fields
$g(x) = x_0$ and $h(x) = x_0^2$ and smooth integrable Gaussian density $\rho(x) = \exp(-x_0^2)$
satisfy $[\mathcal{A}_g, \mathcal{A}_h]\rho(1/2) = \frac{3}{4} e^{-1/4}$, whereas the stated
formula $[g, h] \cdot \nabla\rho(1/2)$ gives $-\frac{1}{4} e^{-1/4}$. -/
theorem erratum_pfGeneratorCommutator_ne_stated :
    ∃ (g h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (ρ : EuclideanSpace ℝ (Fin 1) → ℝ) (x : EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ ⊤ g ∧ ContDiff ℝ ⊤ h ∧ ContDiff ℝ ⊤ ρ ∧ Integrable ρ volume ∧
        x = WithLp.toLp 2 ![1 / 2] ∧
        pfGeneratorCommutator g h ρ x = (3 / 4) * Real.exp (-1 / 4) ∧
        pfGeneratorCommutator_stated g h ρ x = -(1 / 4) * Real.exp (-1 / 4) ∧
        pfGeneratorCommutator g h ρ x ≠ pfGeneratorCommutator_stated g h ρ x := by
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
  have hx₀ : x₀ 0 = 1 / 2 := rfl
  have hg_cd : ∀ y, coordDeriv 0 (fun z ↦ erratumCommG z 0) y = 1 := fun y ↦ by
    change coordDeriv 0 (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) y = 1
    rw [coordDeriv_coord]; simp
  refine ⟨erratumCommG, erratumCommH, erratumCommRho, x₀,
    erratumCommG_contDiff, erratumCommH_contDiff, erratumCommRho_contDiff,
    erratumCommRho_integrable, rfl, ?_⟩
  have hbr : VectorField.lieBracket ℝ erratumCommG erratumCommH x₀ 0 = 1 / 4 := by
    rw [lieBracket_apply_coord (erratumCommG_contDiff.differentiable (by norm_num) x₀)
      (erratumCommH_contDiff.differentiable (by norm_num) x₀) 0]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      coordDeriv_erratumCommH, hg_cd]
    change x₀ 0 * (2 * x₀ 0) - (x₀ 0) ^ 2 * 1 = 1 / 4; rw [hx₀]; norm_num
  have hdiv_br : vecDiv (VectorField.lieBracket ℝ erratumCommG erratumCommH) x₀ = 1 := by
    have hdivG : vecDiv erratumCommG = fun _ ↦ (1 : ℝ) := funext fun y ↦ by
      rw [vecDiv_def, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hg_cd]
    have hdivH : vecDiv erratumCommH = fun y ↦ (2 : ℝ) • y 0 := funext fun y ↦ by
      rw [vecDiv_def, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero,
        coordDeriv_erratumCommH]; rfl
    rw [vecDiv_lieBracket_eq (erratumCommG_contDiff.of_le (by norm_num))
      (erratumCommH_contDiff.of_le (by norm_num)) x₀, hdivG, hdivH]
    simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero,
      coordDeriv_const_smul, coordDeriv_coord, coordDeriv_const, ↓reduceIte, mul_zero, sub_zero]
    rw [smul_eq_mul, mul_one]; change x₀ 0 * 2 = 1; rw [hx₀]; norm_num
  have h_stated : pfGeneratorCommutator_stated erratumCommG erratumCommH erratumCommRho x₀ =
      -(1 / 4) * Real.exp (-1 / 4) := by
    rw [pfGeneratorCommutator_stated_def, koopmanGenerator_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      coordDeriv_erratumCommRho, hbr, hx₀]
    rw [show Real.exp (-(1 / 2 : ℝ) ^ 2) = Real.exp (-1 / 4) by norm_num]; ring
  have h_actual : pfGeneratorCommutator erratumCommG erratumCommH erratumCommRho x₀ =
      (3 / 4) * Real.exp (-1 / 4) := by
    rw [pfGeneratorCommutator_eq (erratumCommG_contDiff.of_le (by norm_num))
      (erratumCommH_contDiff.of_le (by norm_num))
      (erratumCommRho_contDiff.of_le (by norm_num)) x₀,
      hdiv_br, ← pfGeneratorCommutator_stated_def, h_stated]
    simp only [erratumCommRho, hx₀]
    rw [show Real.exp (-(1 / 2 : ℝ) ^ 2) = Real.exp (-1 / 4) by norm_num]; ring
  exact ⟨h_actual, h_stated, by rw [h_actual, h_stated]; linarith [Real.exp_pos (-1 / 4)]⟩

/-! #### Nested Commutator Identities -/

/-- Nested Koopman generator commutator identity:
$[\mathcal{C}_g, [\mathcal{C}_g, \mathcal{C}_h]]\theta = \mathcal{C}_{[g, [g, h]]}\theta$. -/
theorem koopmanGenerator_nested_commutator
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) (hθ : ContDiff ℝ 3 θ)
    (x : EuclideanSpace ℝ (Fin n)) :
    koopmanGenerator g (koopmanGeneratorCommutator g h θ) x -
        koopmanGeneratorCommutator g h (koopmanGenerator g θ) x =
      koopmanGenerator (VectorField.lieBracket ℝ g (VectorField.lieBracket ℝ g h)) θ x := by
  have hg1 := hg.of_le one_le_two; have hh1 := hh.of_le one_le_two
  have hθ2 : ContDiff ℝ 2 θ := hθ.of_le (by norm_num)
  have hfun : koopmanGeneratorCommutator g h θ =
      fun y ↦ koopmanGenerator (VectorField.lieBracket ℝ g h) θ y :=
    funext fun y ↦ koopmanGeneratorCommutator_eq hg1 hh1 hθ2 y
  rw [hfun, koopmanGeneratorCommutator_eq hg1 hh1 (contDiff_koopmanGenerator (m := 2) hg hθ) x,
    ← koopmanGeneratorCommutator_def g (VectorField.lieBracket ℝ g h) θ x,
    koopmanGeneratorCommutator_eq hg1
      (hg.lieBracket_vectorField (m := 1) (n := 2) hh (by norm_num)) hθ2 x]

/-- Nested Perron-Frobenius generator commutator identity:
$[\mathcal{A}_g, [\mathcal{A}_g, \mathcal{A}_h]]\rho = \mathcal{A}_{[g, [g, h]]}\rho$. -/
theorem pfGenerator_nested_commutator
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 3 h) (hρ : ContDiff ℝ 3 ρ)
    (x : EuclideanSpace ℝ (Fin n)) :
    pfGenerator g (pfGeneratorCommutator g h ρ) x -
        pfGeneratorCommutator g h (pfGenerator g ρ) x =
      pfGenerator (VectorField.lieBracket ℝ g (VectorField.lieBracket ℝ g h)) ρ x := by
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  have hh2 : ContDiff ℝ 2 h := hh.of_le (by norm_num)
  have hρ2 : ContDiff ℝ 2 ρ := hρ.of_le (by norm_num)
  have hfun : pfGeneratorCommutator g h ρ =
      fun y ↦ (-1 : ℝ) * pfGenerator (VectorField.lieBracket ℝ g h) ρ y :=
    funext fun y ↦ by rw [pfGeneratorCommutator_eq_neg_pfGenerator_lieBracket hg2 hh2 hρ2 y]; ring
  rw [hfun, pfGenerator_smul,
    pfGeneratorCommutator_eq_neg_pfGenerator_lieBracket hg2 hh2
      (contDiff_pfGenerator (m := 2) hg hρ) x]
  have hsub : (-1 : ℝ) * pfGenerator g (pfGenerator (VectorField.lieBracket ℝ g h) ρ) x -
      -pfGenerator (VectorField.lieBracket ℝ g h) (pfGenerator g ρ) x =
      -pfGeneratorCommutator g (VectorField.lieBracket ℝ g h) ρ x := by
    rw [pfGeneratorCommutator_def]; ring
  rw [hsub, pfGeneratorCommutator_eq_neg_pfGenerator_lieBracket hg2
    (hg.lieBracket_vectorField (m := 2) (n := 3) hh (by norm_num)) hρ2 x, neg_neg]

/-- Specialization of `pfGenerator_nested_commutator` to divergence-free vector fields:
$[\mathcal{A}_g, [\mathcal{A}_g, \mathcal{A}_h]]\rho = -[g, [g, h]] \cdot \nabla\rho$. -/
theorem pfGenerator_nested_commutator_of_isDivFree
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 3 h) (hρ : ContDiff ℝ 3 ρ)
    (hg_div : IsDivFree g) (hh_div : IsDivFree h) (x : EuclideanSpace ℝ (Fin n)) :
    pfGenerator g (pfGeneratorCommutator g h ρ) x -
        pfGeneratorCommutator g h (pfGenerator g ρ) x =
      -koopmanGenerator (VectorField.lieBracket ℝ g (VectorField.lieBracket ℝ g h)) ρ x := by
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  have hh2 : ContDiff ℝ 2 h := hh.of_le (by norm_num)
  have hnested_div : IsDivFree (VectorField.lieBracket ℝ g (VectorField.lieBracket ℝ g h)) :=
    isDivFree_lieBracket hg2 (hg.lieBracket_vectorField (m := 2) (n := 3) hh (by norm_num))
      hg_div (isDivFree_lieBracket hg2 hh2 hg_div hh_div)
  rw [pfGenerator_nested_commutator hg hh hρ x,
    pfGenerator_eq_neg_vecDiv_add_koopmanGenerator, hnested_div.2 x, zero_mul, zero_add]

/-- Symmetrized nested Lie bracket identity:
$[g, [g, h]] + [h, [h, g]] = [g - h, [g, h]]$. -/
theorem nested_lieBracket_sum_eq
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : Differentiable ℝ g) (hh : Differentiable ℝ h) :
    VectorField.lieBracket ℝ g (VectorField.lieBracket ℝ g h) +
        VectorField.lieBracket ℝ h (VectorField.lieBracket ℝ h g) =
      VectorField.lieBracket ℝ (g - h) (VectorField.lieBracket ℝ g h) := by
  let W := VectorField.lieBracket ℝ g h
  have hswap : VectorField.lieBracket ℝ h g = fun y ↦ -W y :=
    funext fun y ↦ VectorField.lieBracket_swap
  refine funext fun x ↦ ?_
  have h2 : VectorField.lieBracket ℝ h (VectorField.lieBracket ℝ h g) x =
      -VectorField.lieBracket ℝ h W x := by
    rw [hswap]
    change fderiv ℝ (fun y ↦ -W y) x (h x) - fderiv ℝ h x (-W x) =
      -(fderiv ℝ W x (h x) - fderiv ℝ h x (W x))
    rw [fderiv_fun_neg]; simp [sub_eq_add_neg, add_comm]
  have hsub : VectorField.lieBracket ℝ (g - h) W x =
      VectorField.lieBracket ℝ g W x - VectorField.lieBracket ℝ h W x := by
    change fderiv ℝ W x ((g - h) x) - fderiv ℝ (g - h) x (W x) =
      (fderiv ℝ W x (g x) - fderiv ℝ g x (W x)) - (fderiv ℝ W x (h x) - fderiv ℝ h x (W x))
    rw [Pi.sub_apply, map_sub, fderiv_sub (hg x) (hh x), sub_apply]; abel
  change VectorField.lieBracket ℝ g W x +
    VectorField.lieBracket ℝ h (VectorField.lieBracket ℝ h g) x =
    VectorField.lieBracket ℝ (g - h) W x
  rw [h2, hsub, sub_eq_add_neg]

/-- Sum of nested Koopman generator commutators in terms of `[g - h, [g, h]]`. -/
theorem koopmanGenerator_nested_commutator_sum
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) (hθ : ContDiff ℝ 3 θ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (koopmanGenerator g (koopmanGeneratorCommutator g h θ) x -
        koopmanGeneratorCommutator g h (koopmanGenerator g θ) x) +
      (koopmanGenerator h (koopmanGeneratorCommutator h g θ) x -
        koopmanGeneratorCommutator h g (koopmanGenerator h θ) x) =
      koopmanGenerator (VectorField.lieBracket ℝ (g - h) (VectorField.lieBracket ℝ g h)) θ x := by
  rw [koopmanGenerator_nested_commutator hg hh hθ x,
    koopmanGenerator_nested_commutator hh hg hθ x, ← koopmanGenerator_sum_field,
    nested_lieBracket_sum_eq (hg.differentiable (by norm_num)) (hh.differentiable (by norm_num))]

/-- Sum of nested Perron-Frobenius generator commutators in terms of `[g - h, [g, h]]`. -/
theorem pfGenerator_nested_commutator_sum
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 3 h) (hρ : ContDiff ℝ 3 ρ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (pfGenerator g (pfGeneratorCommutator g h ρ) x -
        pfGeneratorCommutator g h (pfGenerator g ρ) x) +
      (pfGenerator h (pfGeneratorCommutator h g ρ) x -
        pfGeneratorCommutator h g (pfGenerator h ρ) x) =
      pfGenerator (VectorField.lieBracket ℝ (g - h) (VectorField.lieBracket ℝ g h)) ρ x := by
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  have hh2 : ContDiff ℝ 2 h := hh.of_le (by norm_num)
  have h1 := ((hg2.lieBracket_vectorField (m := 1) (n := 2)
    (hg.lieBracket_vectorField (m := 2) (n := 3) hh (by norm_num))
    (by norm_num)).differentiable one_ne_zero) x
  have h2 := ((hh2.lieBracket_vectorField (m := 1) (n := 2)
    (hh.lieBracket_vectorField (m := 2) (n := 3) hg (by norm_num))
    (by norm_num)).differentiable one_ne_zero) x
  rw [pfGenerator_nested_commutator hg hh hρ x,
    pfGenerator_nested_commutator hh hg hρ x, ← pfGenerator_sum_field ρ h1 h2,
    nested_lieBracket_sum_eq (hg.differentiable (by norm_num)) (hh.differentiable (by norm_num))]

end LieBracketAndErratum

/-! ### Commutation Equivalences -/

section CommutationEquivalences

variable {n : ℕ}

/-- Two globally Lipschitz `C²` vector fields have vanishing Lie bracket if and only if their
Koopman composition operators commute at all times and on all observables. -/
theorem lieBracket_eq_zero_iff_koopmanDensity_comm {K₁ K₂ : NNReal}
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LipschitzWith K₁ g) (hh_lip : LipschitzWith K₂ h)
    (hg_s : ContDiff ℝ 2 g) (hh_s : ContDiff ℝ 2 h) :
    VectorField.lieBracket ℝ g h = 0 ↔
      ∀ (s t : ℝ) (θ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)),
        koopmanDensity (TauCeti.flowOfLipschitz g hg_lip) s
            (koopmanDensity (TauCeti.flowOfLipschitz h hh_lip) t θ) x =
          koopmanDensity (TauCeti.flowOfLipschitz h hh_lip) t
            (koopmanDensity (TauCeti.flowOfLipschitz g hg_lip) s θ) x := by
  have hg1 := hg_s.of_le one_le_two; have hh1 := hh_s.of_le one_le_two
  refine ⟨fun hbr s t θ x ↦
    koopmanDensity_flowOfLipschitz_comm hg_lip hh_lip hg1 hh1 hbr s t θ x, fun hcomm ↦ ?_⟩
  apply TauCeti.lieBracket_eq_zero_of_flowOfLipschitz_comm hg_lip hg1 hh_lip
    (hh1.differentiable one_ne_zero)
  intro s t x; ext j
  simpa [koopmanDensity_apply] using (hcomm s t (fun y ↦ y j) x).symm

/-- Two globally Lipschitz `C²` vector fields have vanishing Lie bracket if and only if their
Perron-Frobenius operators commute at all times and on all densities. -/
theorem lieBracket_eq_zero_iff_pfDensity_comm {K₁ K₂ : NNReal}
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LipschitzWith K₁ g) (hh_lip : LipschitzWith K₂ h)
    (hg_s : ContDiff ℝ 2 g) (hh_s : ContDiff ℝ 2 h) :
    VectorField.lieBracket ℝ g h = 0 ↔
      ∀ (s t : ℝ) (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)),
        pfDensity (TauCeti.flowOfLipschitz g hg_lip) s
            (pfDensity (TauCeti.flowOfLipschitz h hh_lip) t ρ) x =
          pfDensity (TauCeti.flowOfLipschitz h hh_lip) t
            (pfDensity (TauCeti.flowOfLipschitz g hg_lip) s ρ) x := by
  have hg1 := hg_s.of_le one_le_two; have hh1 := hh_s.of_le one_le_two
  refine ⟨fun hbr s t ρ x ↦
    pfDensity_flowOfLipschitz_comm hg_lip hh_lip hg1 hh1 hbr s t ρ x, fun hcomm ↦ ?_⟩
  have hdg := TauCeti.differentiable_flowOfLipschitz_apply hg_lip hg1
  have hdh := TauCeti.differentiable_flowOfLipschitz_apply hh_lip hh1
  apply TauCeti.lieBracket_eq_zero_of_flowOfLipschitz_comm hg_lip hg1 hh_lip
    (hh1.differentiable one_ne_zero)
  intro s t x
  let F := TauCeti.flowOfLipschitz h hh_lip t ∘ TauCeti.flowOfLipschitz g hg_lip s
  let G := TauCeti.flowOfLipschitz g hg_lip s ∘ TauCeti.flowOfLipschitz h hh_lip t
  have h_eval (ρ : EuclideanSpace ℝ (Fin n) → ℝ) :
      pfDensity (TauCeti.flowOfLipschitz g hg_lip) (-s)
        (pfDensity (TauCeti.flowOfLipschitz h hh_lip) (-t) ρ) x =
        ρ (F x) * |LinearMap.det (fderiv ℝ F x).toLinearMap| := by
    rw [pfDensity_comp_flow hdg hdh (-s) (-t) ρ x]; dsimp only [F]; rw [neg_neg, neg_neg]
  have h_eval' (ρ : EuclideanSpace ℝ (Fin n) → ℝ) :
      pfDensity (TauCeti.flowOfLipschitz h hh_lip) (-t)
        (pfDensity (TauCeti.flowOfLipschitz g hg_lip) (-s) ρ) x =
        ρ (G x) * |LinearMap.det (fderiv ℝ G x).toLinearMap| := by
    rw [pfDensity_comp_flow hdh hdg (-t) (-s) ρ x]; dsimp only [G]; rw [neg_neg, neg_neg]
  have hdet_eq : |LinearMap.det (fderiv ℝ F x).toLinearMap| =
      |LinearMap.det (fderiv ℝ G x).toLinearMap| := by
    have h1 := hcomm (-s) (-t) (fun _ ↦ 1) x; rw [h_eval, h_eval'] at h1; simpa using h1
  have hdet_ne : |LinearMap.det (fderiv ℝ F x).toLinearMap| ≠ 0 := by
    dsimp only [F]
    rw [abs_det_fderiv_comp (hdh t (TauCeti.flowOfLipschitz g hg_lip s x)) (hdg s x)]
    exact mul_ne_zero
      (ne_of_gt (abs_pos_of_pos (det_fderiv_flowOfLipschitz_pos hh_lip hh1
        (TauCeti.flowOfLipschitz g hg_lip s x) t)))
      (ne_of_gt (abs_pos_of_pos (det_fderiv_flowOfLipschitz_pos hg_lip hg1 x s)))
  ext j
  have hj := hcomm (-s) (-t) (fun y ↦ y j) x
  rw [h_eval, h_eval', ← hdet_eq] at hj; exact (mul_right_cancel₀ hdet_ne hj).symm

/-- Vanishing of `[g, h]` is equivalent to vanishing of the Koopman generator commutator on all
`C²` observables. -/
theorem lieBracket_eq_zero_iff_koopmanGeneratorCommutator_eq_zero
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h) :
    VectorField.lieBracket ℝ g h = 0 ↔
      ∀ (θ : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ 2 θ →
        ∀ x : EuclideanSpace ℝ (Fin n), koopmanGeneratorCommutator g h θ x = 0 := by
  refine ⟨fun hbr θ hθ x ↦ ?_, fun hcomm ↦ ?_⟩
  · rw [koopmanGeneratorCommutator_eq hg hh hθ x, hbr, koopmanGenerator_def]; simp
  · ext x j
    have hc := hcomm (fun y ↦ y j) ((contDiff_proj_coord j).of_le le_top) x
    rwa [koopmanGeneratorCommutator_eq hg hh ((contDiff_proj_coord j).of_le le_top) x,
      koopmanGenerator_coord] at hc

/-- Vanishing of `[g, h]` is equivalent to vanishing of the Perron-Frobenius generator commutator
on all `C²` densities. -/
theorem lieBracket_eq_zero_iff_pfGeneratorCommutator_eq_zero
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) :
    VectorField.lieBracket ℝ g h = 0 ↔
      ∀ (ρ : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ 2 ρ →
        ∀ x : EuclideanSpace ℝ (Fin n), pfGeneratorCommutator g h ρ x = 0 := by
  refine ⟨fun hbr ρ hρ x ↦ ?_, fun hcomm ↦ ?_⟩
  · rw [pfGeneratorCommutator_eq_neg_pfGenerator_lieBracket hg hh hρ x, hbr, pfGenerator_def]
    simp [vecDiv_def]
  · ext x j
    have h1 := hcomm (fun _ ↦ 1) contDiff_const x
    rw [pfGeneratorCommutator_eq_neg_pfGenerator_lieBracket hg hh contDiff_const x,
      pfGenerator_const_one, neg_neg] at h1
    have h2 := hcomm (fun y ↦ y j) ((contDiff_proj_coord j).of_le le_top) x
    rwa [pfGeneratorCommutator_eq_neg_pfGenerator_lieBracket hg hh
      ((contDiff_proj_coord j).of_le le_top) x, pfGenerator_coord,
      h1, zero_mul, zero_add, neg_neg] at h2

end CommutationEquivalences

/-! ### Planar Examples of Commuting Vector Fields -/

section PlanarExamples

/-! #### Harmonic-Oscillator Primitive Splitting -/

/-- First planar vector field $g(x) = (x_1, -\omega^2 x_0)$ in 0-indexed coordinates. -/
def example1_g (ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 1, -(ω ^ 2 * x 0)]

/-- Second planar vector field $h(x) = (-x_1 / \omega^2, x_0)$ in 0-indexed coordinates. -/
def example1_h (ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(x 1 / ω ^ 2), x 0]

/-- Definitional unfolding of `example1_g`. -/
lemma example1_g_def (ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    example1_g ω x = WithLp.toLp 2 ![x 1, -(ω ^ 2 * x 0)] := rfl

/-- Definitional unfolding of `example1_h`. -/
lemma example1_h_def (ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    example1_h ω x = WithLp.toLp 2 ![-(x 1 / ω ^ 2), x 0] := rfl

/-- First component of `example1_g`. -/
@[simp, grind =] lemma example1_g_apply_zero (ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    example1_g ω x 0 = x 1 := rfl

/-- Second component of `example1_g`. -/
@[simp, grind =] lemma example1_g_apply_one (ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    example1_g ω x 1 = -(ω ^ 2 * x 0) := rfl

/-- First component of `example1_h`. -/
@[simp, grind =] lemma example1_h_apply_zero (ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    example1_h ω x 0 = -(x 1 / ω ^ 2) := rfl

/-- Second component of `example1_h`. -/
@[simp, grind =] lemma example1_h_apply_one (ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    example1_h ω x 1 = x 0 := rfl

/-- Smoothness of `example1_g ω`. -/
theorem contDiff_example1_g (ω : ℝ) : ContDiff ℝ ⊤ (example1_g ω) :=
  contDiff_toLp_fin2 (contDiff_proj_coord 1) (contDiff_const.mul (contDiff_proj_coord 0)).neg

/-- Smoothness of `example1_h ω`. -/
theorem contDiff_example1_h (ω : ℝ) : ContDiff ℝ ⊤ (example1_h ω) :=
  contDiff_toLp_fin2 ((contDiff_proj_coord 1).div_const (ω ^ 2)).neg (contDiff_proj_coord 0)

private lemma coordDeriv_smul_coord (c : ℝ) (i j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    coordDeriv i (fun y : EuclideanSpace ℝ (Fin 2) ↦ c • y j) x = if i = j then c else 0 := by
  rw [coordDeriv_const_smul, coordDeriv_coord]; by_cases hij : i = j <;> simp [hij]

/-- `example1_g ω` is divergence-free for every $\omega \in \mathbb{R}$. -/
theorem isDivFree_example1_g (ω : ℝ) : IsDivFree (example1_g ω) := by
  refine ⟨(contDiff_example1_g ω).differentiable (by norm_num), fun x ↦ ?_⟩
  have h0 : (fun y ↦ example1_g ω y 0) = fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 := rfl
  have h1 : (fun y ↦ example1_g ω y 1) = fun y : EuclideanSpace ℝ (Fin 2) ↦ (-(ω ^ 2)) • y 0 :=
    funext fun y ↦ by simp
  rw [vecDiv_def, Fin.sum_univ_two, h0, h1, coordDeriv_coord, coordDeriv_smul_coord]; simp

/-- `example1_h ω` is divergence-free for every $\omega \in \mathbb{R}$. -/
theorem isDivFree_example1_h (ω : ℝ) : IsDivFree (example1_h ω) := by
  refine ⟨(contDiff_example1_h ω).differentiable (by norm_num), fun x ↦ ?_⟩
  have h0 : (fun y ↦ example1_h ω y 0) =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ (-(1 / ω ^ 2)) • y 1 :=
    funext fun y ↦ by simp [div_eq_mul_inv, mul_comm]
  have h1 : (fun y ↦ example1_h ω y 1) = fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 := rfl
  rw [vecDiv_def, Fin.sum_univ_two, h0, h1, coordDeriv_smul_coord, coordDeriv_coord]; simp

/-- Global Lipschitz bound for `example1_g ω`. -/
theorem lipschitzWith_example1_g (ω : ℝ) :
    LipschitzWith ⟨1 + ω ^ 2, by positivity⟩ (example1_g ω) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]; have hK : (0 : ℝ) ≤ 1 + ω ^ 2 := by positivity
  change ‖example1_g ω x - example1_g ω y‖ ≤ (1 + ω ^ 2) * ‖x - y‖
  refine norm_le_of_norm_sq_le (mul_nonneg hK (norm_nonneg (x - y))) ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, example1_g_apply_zero, example1_g_apply_one]
  have h1 : (1 : ℝ) ≤ (1 + ω ^ 2) ^ 2 := by nlinarith [sq_nonneg ω]
  have h2 : ω ^ 4 ≤ (1 + ω ^ 2) ^ 2 := by nlinarith [sq_nonneg ω, sq_nonneg (ω ^ 2)]
  rw [show (x 1 - y 1) ^ 2 + (-(ω ^ 2 * x 0) - -(ω ^ 2 * y 0)) ^ 2 =
    1 * (x 1 - y 1) ^ 2 + ω ^ 4 * (x 0 - y 0) ^ 2 by ring]
  nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]

/-- Global Lipschitz bound for `example1_h ω`. -/
theorem lipschitzWith_example1_h (ω : ℝ) :
    LipschitzWith ⟨1 + 1 / ω ^ 2, by positivity⟩ (example1_h ω) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]; have hK : (0 : ℝ) ≤ 1 + 1 / ω ^ 2 := by positivity
  change ‖example1_h ω x - example1_h ω y‖ ≤ (1 + 1 / ω ^ 2) * ‖x - y‖
  have hc : 0 ≤ 1 / ω ^ 2 := by positivity
  refine norm_le_of_norm_sq_le (mul_nonneg hK (norm_nonneg (x - y))) ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, example1_h_apply_zero, example1_h_apply_one]
  have h1 : (1 : ℝ) ≤ (1 + 1 / ω ^ 2) ^ 2 := by nlinarith
  have h2 : (1 / ω ^ 2) ^ 2 ≤ (1 + 1 / ω ^ 2) ^ 2 := by nlinarith
  rw [show (-(x 1 / ω ^ 2) - -(y 1 / ω ^ 2)) ^ 2 + (x 0 - y 0) ^ 2 =
    1 * (x 0 - y 0) ^ 2 + (1 / ω ^ 2) ^ 2 * (x 1 - y 1) ^ 2 by ring]
  nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]

/-- Vanishing Lie bracket $[g, h] = 0$ for `example1_g ω` and `example1_h ω` when $\omega \ne 0$. -/
theorem lieBracket_example1_eq_zero {ω : ℝ} (hω : ω ≠ 0) :
    VectorField.lieBracket ℝ (example1_g ω) (example1_h ω) = 0 := by
  have hg_d := (contDiff_example1_g ω).differentiable (by norm_num)
  have hh_d := (contDiff_example1_h ω).differentiable (by norm_num)
  have hω2 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  have hg0 : (fun y ↦ example1_g ω y 0) = fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 := rfl
  have hg1 : (fun y ↦ example1_g ω y 1) = fun y : EuclideanSpace ℝ (Fin 2) ↦ (-(ω ^ 2)) • y 0 :=
    funext fun y ↦ by simp
  have hh0 : (fun y ↦ example1_h ω y 0) =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ (-(1 / ω ^ 2)) • y 1 :=
    funext fun y ↦ by simp [div_eq_mul_inv, mul_comm]
  have hh1 : (fun y ↦ example1_h ω y 1) = fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 := rfl
  ext x j; fin_cases j
  · change VectorField.lieBracket ℝ (example1_g ω) (example1_h ω) x 0 = 0
    rw [lieBracket_apply_coord (hg_d x) (hh_d x) 0, Fin.sum_univ_two, hh0, hg0,
      coordDeriv_smul_coord, coordDeriv_smul_coord, coordDeriv_coord, coordDeriv_coord]
    simp only [example1_g_apply_zero, example1_g_apply_one,
      example1_h_apply_zero, example1_h_apply_one, Fin.zero_eq_one_iff, Nat.succ_succ_ne_one,
      ↓reduceIte]; field_simp [hω2]; ring
  · change VectorField.lieBracket ℝ (example1_g ω) (example1_h ω) x 1 = 0
    rw [lieBracket_apply_coord (hg_d x) (hh_d x) 1, Fin.sum_univ_two, hh1, hg1,
      coordDeriv_coord, coordDeriv_coord, coordDeriv_smul_coord, coordDeriv_smul_coord]
    simp only [example1_g_apply_zero, example1_g_apply_one,
      example1_h_apply_zero, example1_h_apply_one, Nat.succ_succ_ne_one, ↓reduceIte,
      Fin.one_eq_zero_iff]; field_simp [hω2]; ring

/-- Commutation of Perron-Frobenius generators for `example1_g ω` and `example1_h ω`
($\omega \ne 0$). -/
theorem pfGenerator_example1_comm {ω : ℝ} (hω : ω ≠ 0)
    {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : ContDiff ℝ 2 ρ) (x : EuclideanSpace ℝ (Fin 2)) :
    pfGenerator (example1_g ω) (pfGenerator (example1_h ω) ρ) x =
      pfGenerator (example1_h ω) (pfGenerator (example1_g ω) ρ) x := by
  refine sub_eq_zero.mp ?_
  rw [← pfGeneratorCommutator_def, pfGeneratorCommutator_eq_neg_pfGenerator_lieBracket
    ((contDiff_example1_g ω).of_le (by norm_num))
    ((contDiff_example1_h ω).of_le (by norm_num)) hρ x,
    lieBracket_example1_eq_zero hω, pfGenerator_def]; simp [vecDiv_def]

/-- Commutation of Koopman generators for `example1_g ω` and `example1_h ω` ($\omega \ne 0$). -/
theorem koopmanGenerator_example1_comm {ω : ℝ} (hω : ω ≠ 0)
    {θ : EuclideanSpace ℝ (Fin 2) → ℝ} (hθ : ContDiff ℝ 2 θ) (x : EuclideanSpace ℝ (Fin 2)) :
    koopmanGenerator (example1_g ω) (koopmanGenerator (example1_h ω) θ) x =
      koopmanGenerator (example1_h ω) (koopmanGenerator (example1_g ω) θ) x := by
  refine sub_eq_zero.mp ?_
  rw [← koopmanGeneratorCommutator_def, koopmanGeneratorCommutator_eq
    ((contDiff_example1_g ω).of_le (by norm_num))
    ((contDiff_example1_h ω).of_le (by norm_num)) hθ x,
    lieBracket_example1_eq_zero hω, koopmanGenerator_def]; simp

/-- Perron-Frobenius operator factorization for `example1_g ω + example1_h ω` ($\omega \ne 0$). -/
theorem pfDensity_example1_add_eq_comp {ω : ℝ} (hω : ω ≠ 0)
    (t : ℝ) (ρ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pfDensity (TauCeti.flowOfLipschitz (example1_g ω + example1_h ω)
        ((lipschitzWith_example1_g ω).add (lipschitzWith_example1_h ω))) t ρ x =
      pfDensity (TauCeti.flowOfLipschitz (example1_g ω) (lipschitzWith_example1_g ω)) t
        (pfDensity (TauCeti.flowOfLipschitz (example1_h ω) (lipschitzWith_example1_h ω)) t ρ)
        x :=
  pfDensity_flowOfLipschitz_add_eq_comp (lipschitzWith_example1_g ω)
    (lipschitzWith_example1_h ω) ((contDiff_example1_g ω).of_le (by norm_num))
    ((contDiff_example1_h ω).of_le (by norm_num)) (lieBracket_example1_eq_zero hω) t ρ x

/-- Koopman composition operator factorization for `example1_g ω + example1_h ω` ($\omega \ne 0$).
-/
theorem koopmanDensity_example1_add_eq_comp {ω : ℝ} (hω : ω ≠ 0)
    (t : ℝ) (θ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    koopmanDensity (TauCeti.flowOfLipschitz (example1_g ω + example1_h ω)
        ((lipschitzWith_example1_g ω).add (lipschitzWith_example1_h ω))) t θ x =
      koopmanDensity (TauCeti.flowOfLipschitz (example1_g ω) (lipschitzWith_example1_g ω)) t
        (koopmanDensity (TauCeti.flowOfLipschitz (example1_h ω) (lipschitzWith_example1_h ω)) t
          θ) x :=
  koopmanDensity_flowOfLipschitz_add_eq_comp (lipschitzWith_example1_g ω)
    (lipschitzWith_example1_h ω) ((contDiff_example1_g ω).of_le (by norm_num))
    ((contDiff_example1_h ω).of_le (by norm_num)) (lieBracket_example1_eq_zero hω) t θ x

/-! #### Non-Divergence-Free Commuting Polynomial Vector Fields -/

/-- Planar polynomial vector field $g(x) = (-x_0 - x_0 x_1 - x_0^3, -x_1 - x_1^2 + x_0^2 + x_0^4)$.
-/
def example2_g (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-x 0 - x 0 * x 1 - (x 0) ^ 3, -x 1 - (x 1) ^ 2 + (x 0) ^ 2 + (x 0) ^ 4]

/-- Planar polynomial vector field $h(x) = (-x_1, x_0 + 3 x_0 x_1 + x_0^3)$. -/
def example2_h (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-x 1, x 0 + 3 * x 0 * x 1 + (x 0) ^ 3]

/-- Definitional unfolding of `example2_g`. -/
lemma example2_g_def (x : EuclideanSpace ℝ (Fin 2)) :
    example2_g x = WithLp.toLp 2
      ![-x 0 - x 0 * x 1 - (x 0) ^ 3, -x 1 - (x 1) ^ 2 + (x 0) ^ 2 + (x 0) ^ 4] := rfl

/-- Definitional unfolding of `example2_h`. -/
lemma example2_h_def (x : EuclideanSpace ℝ (Fin 2)) :
    example2_h x = WithLp.toLp 2 ![-x 1, x 0 + 3 * x 0 * x 1 + (x 0) ^ 3] := rfl

/-- First component of `example2_g`. -/
@[simp, grind =] lemma example2_g_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    example2_g x 0 = -x 0 - x 0 * x 1 - (x 0) ^ 3 := rfl

/-- Second component of `example2_g`. -/
@[simp, grind =] lemma example2_g_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    example2_g x 1 = -x 1 - (x 1) ^ 2 + (x 0) ^ 2 + (x 0) ^ 4 := rfl

/-- First component of `example2_h`. -/
@[simp, grind =] lemma example2_h_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    example2_h x 0 = -x 1 := rfl

/-- Second component of `example2_h`. -/
@[simp, grind =] lemma example2_h_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    example2_h x 1 = x 0 + 3 * x 0 * x 1 + (x 0) ^ 3 := rfl

/-- Smoothness of `example2_g`. -/
theorem contDiff_example2_g : ContDiff ℝ ⊤ example2_g := by
  have hc0 := contDiff_proj_coord (n := 2) 0
  have hc1 := contDiff_proj_coord (n := 2) 1
  exact contDiff_toLp_fin2 ((hc0.neg.sub (hc0.mul hc1)).sub (hc0.pow 3))
    (((hc1.neg.sub (hc1.pow 2)).add (hc0.pow 2)).add (hc0.pow 4))

/-- Smoothness of `example2_h`. -/
theorem contDiff_example2_h : ContDiff ℝ ⊤ example2_h := by
  have hc0 := contDiff_proj_coord (n := 2) 0
  have hc1 := contDiff_proj_coord (n := 2) 1
  exact contDiff_toLp_fin2 hc1.neg
    ((hc0.add ((contDiff_const.mul hc0).mul hc1)).add (hc0.pow 3))

private lemma coordDeriv_zero_example2_g (x : EuclideanSpace ℝ (Fin 2)) :
    coordDeriv 0 (fun y ↦ example2_g y 0) x = -1 - x 1 - 3 * (x 0) ^ 2 :=
  coordDeriv_fin2_line (contDiff_coord contDiff_example2_g 0) (fun s ↦ by simp [example2_g])
    fun hs ↦ ((hs.neg.sub (hs.mul_const (x 1))).sub (hs.fun_pow 3)).congr_deriv (by simp)

private lemma coordDeriv_one_example2_g_zero (x : EuclideanSpace ℝ (Fin 2)) :
    coordDeriv 1 (fun y ↦ example2_g y 0) x = -x 0 :=
  coordDeriv_fin2_line (contDiff_coord contDiff_example2_g 0) (fun s ↦ by simp [example2_g])
    fun hs ↦ (((hasDerivAt_const (0 : ℝ) (-x 0)).sub (hs.const_mul (x 0))).sub_const
      ((x 0) ^ 3)).congr_deriv (by simp)

private lemma coordDeriv_zero_example2_g_one (x : EuclideanSpace ℝ (Fin 2)) :
    coordDeriv 0 (fun y ↦ example2_g y 1) x = 2 * x 0 + 4 * (x 0) ^ 3 :=
  coordDeriv_fin2_line (contDiff_coord contDiff_example2_g 1) (fun s ↦ by simp [example2_g])
    fun hs ↦ (((hasDerivAt_const (0 : ℝ) (-x 1 - (x 1) ^ 2)).add (hs.fun_pow 2)).add
      (hs.fun_pow 4)).congr_deriv (by simp)

private lemma coordDeriv_one_example2_g (x : EuclideanSpace ℝ (Fin 2)) :
    coordDeriv 1 (fun y ↦ example2_g y 1) x = -1 - 2 * x 1 :=
  coordDeriv_fin2_line (contDiff_coord contDiff_example2_g 1) (fun s ↦ by simp [example2_g])
    fun hs ↦ (((hs.neg.sub (hs.fun_pow 2)).add_const ((x 0) ^ 2)).add_const
      ((x 0) ^ 4)).congr_deriv (by simp)

private lemma coordDeriv_zero_example2_h_one (x : EuclideanSpace ℝ (Fin 2)) :
    coordDeriv 0 (fun y ↦ example2_h y 1) x = 1 + 3 * x 1 + 3 * (x 0) ^ 2 :=
  coordDeriv_fin2_line (contDiff_coord contDiff_example2_h 1) (fun s ↦ by simp [example2_h])
    fun hs ↦ ((hs.add ((hs.const_mul 3).mul_const (x 1))).add (hs.fun_pow 3)).congr_deriv (by simp)

private lemma coordDeriv_one_example2_h (x : EuclideanSpace ℝ (Fin 2)) :
    coordDeriv 1 (fun y ↦ example2_h y 1) x = 3 * x 0 :=
  coordDeriv_fin2_line (contDiff_coord contDiff_example2_h 1) (fun s ↦ by simp [example2_h])
    fun hs ↦ (((hasDerivAt_const (0 : ℝ) (x 0)).add (hs.const_mul (3 * x 0))).add_const
      ((x 0) ^ 3)).congr_deriv (by simp)

/-- `example2_g` is not divergence-free, with explicit witness $\nabla \cdot g(0) = -2 \ne 0$. -/
theorem not_isDivFree_example2_g : ¬ IsDivFree example2_g := by
  intro hdiv; have h0 := hdiv.2 0
  rw [vecDiv_def, Fin.sum_univ_two, coordDeriv_zero_example2_g, coordDeriv_one_example2_g] at h0
  simp at h0

/-- `example2_h` is not divergence-free, with explicit witness $\nabla \cdot h(1, 0) = 3 \ne 0$.
-/
theorem not_isDivFree_example2_h : ¬ IsDivFree example2_h := by
  intro hdiv; have h0 := hdiv.2 (EuclideanSpace.single 0 1)
  have hh0 : (fun y ↦ example2_h y 0) = fun y : EuclideanSpace ℝ (Fin 2) ↦ (-1 : ℝ) • y 1 :=
    funext fun y ↦ by simp
  rw [vecDiv_def, Fin.sum_univ_two, hh0, coordDeriv_smul_coord, coordDeriv_one_example2_h] at h0
  simp at h0

/-- Despite neither vector field being divergence-free, `[example2_g, example2_h] = 0`. -/
theorem lieBracket_example2_eq_zero : VectorField.lieBracket ℝ example2_g example2_h = 0 := by
  have hg_d := contDiff_example2_g.differentiable (by norm_num)
  have hh_d := contDiff_example2_h.differentiable (by norm_num)
  have hh0 : (fun y ↦ example2_h y 0) = fun y : EuclideanSpace ℝ (Fin 2) ↦ (-1 : ℝ) • y 1 :=
    funext fun y ↦ by simp
  ext x j; fin_cases j
  · change VectorField.lieBracket ℝ example2_g example2_h x 0 = 0
    rw [lieBracket_apply_coord (hg_d x) (hh_d x) 0, Fin.sum_univ_two, hh0,
      coordDeriv_smul_coord, coordDeriv_smul_coord,
      coordDeriv_zero_example2_g, coordDeriv_one_example2_g_zero]
    simp only [example2_g_apply_zero, example2_g_apply_one,
      example2_h_apply_zero, example2_h_apply_one, Fin.zero_eq_one_iff, Nat.succ_succ_ne_one,
      ↓reduceIte]; ring
  · change VectorField.lieBracket ℝ example2_g example2_h x 1 = 0
    rw [lieBracket_apply_coord (hg_d x) (hh_d x) 1, Fin.sum_univ_two,
      coordDeriv_zero_example2_h_one, coordDeriv_one_example2_h,
      coordDeriv_zero_example2_g_one, coordDeriv_one_example2_g]
    simp only [example2_g_apply_zero, example2_g_apply_one,
      example2_h_apply_zero, example2_h_apply_one]; ring

/-- Vanishing of the Perron-Frobenius generator commutator for `example2_g` and `example2_h`. -/
theorem pfGeneratorCommutator_example2_eq_zero
    {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : ContDiff ℝ 2 ρ) (x : EuclideanSpace ℝ (Fin 2)) :
    pfGeneratorCommutator example2_g example2_h ρ x = 0 := by
  rw [pfGeneratorCommutator_eq_neg_pfGenerator_lieBracket
    (contDiff_example2_g.of_le (by norm_num))
    (contDiff_example2_h.of_le (by norm_num)) hρ x,
    lieBracket_example2_eq_zero, pfGenerator_def]; simp [vecDiv_def]

/-- Vanishing of the Koopman generator commutator for `example2_g` and `example2_h`. -/
theorem koopmanGeneratorCommutator_example2_eq_zero
    {θ : EuclideanSpace ℝ (Fin 2) → ℝ} (hθ : ContDiff ℝ 2 θ) (x : EuclideanSpace ℝ (Fin 2)) :
    koopmanGeneratorCommutator example2_g example2_h θ x = 0 := by
  rw [koopmanGeneratorCommutator_eq
    (contDiff_example2_g.of_le (by norm_num))
    (contDiff_example2_h.of_le (by norm_num)) hθ x,
    lieBracket_example2_eq_zero, koopmanGenerator_def]; simp

end PlanarExamples

end Papers.arxiv_2511_07832
