module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaston Nieuviarts, "Emergence of Lorentz
   symmetry from an almost-commutative twisted spectral triple", arXiv:2502.18105 (v3),
   https://arxiv.org/abs/2502.18105. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18105.PseudoRiemannianManifold
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# Reflected Basis, Coordinate Christoffel Symbols, and Repaired Christoffel Relation

Formalization of the coordinate-basis, reflected-basis, and Christoffel-symbol portion of
Section 4.2 of Gaston Nieuviarts, *Emergence of Lorentz symmetry from an almost-commutative
twisted spectral triple* (`arXiv:2502.18105v3`):

1. **Coordinate partial derivatives and `{±1}` causal signs**:
   - Coordinate partial derivative `partialDeriv`, linearity/product rules, and vanishing
     `partialDeriv_causalSign_eq_zero` (`∂_μ g_a = 0` for any differentiable `{±1}`-valued sign
     function).
2. **Reflected dual and tangent bases and dual metric identities**:
   - Reflected coframe `reflectedDual` (`dx^{r μ} = r^μ_ν dx^ν`) and reflected frame
     `reflectedDerivVec` (`∂_{r μ} = r^ν_μ ∂_ν`), involution determinant
     `det_eq_one_or_neg_one_of_sq_eq_one` (`det r = ±1`), Kronecker duality preservation
     `reflectedDual_pairing`, and metric/inverse-metric identities `reflected_metric_identities`
     (`g_R = g r`, `g_Rᵀ = g_R`, `rᵀ g_R r = g_R`, `g_R⁻¹ = r g⁻¹ = g⁻¹ rᵀ`,
     `r g⁻¹ rᵀ = g⁻¹`, `r g_R⁻¹ rᵀ = g_R⁻¹`).
3. **Coordinate Christoffel symbols and manifold Levi-Civita chart bridge**:
   - Coordinate Christoffel symbols `coordChristoffel`, symmetry `coordChristoffel_comm`, chart
     Gram matrix `chartMetricMatrix`, and bridges `christoffelSymbol_eq_coordChristoffel` and
     `fderiv_chartMetric_eq_coordChristoffel` to `TauCeti.Manifold.christoffelSymbol` and
     `IsMetricCompatible.fderiv_chartMetric_apply`.
4. **Reflected Christoffel symbols and repaired `\label{RelatChristos}`**:
   - Reflected Christoffel symbols `reflectedChristoffel` (`∇_μ ∂_{r ν} = Γ^{r λ}_{μ rν} ∂_{r λ}`),
     unconditional repaired Christoffel identity `repaired_relatChristos` retaining all `∂ r`
     terms, locally-constant specialization `relatChristos_of_deriv_r_eq_zero` when
     `fderiv ℝ r x = 0`, metric compatibility `metricCompat_coordChristoffel`, and the reflected
     metric-compatibility bridge `metricCompat_reflected_bridge` (Remark `L1950–1968`).

## Main declarations

* `Papers.arxiv_2502_18105.partialDeriv`,
  `Papers.arxiv_2502_18105.partialDeriv_causalSign_eq_zero`
* `Papers.arxiv_2502_18105.reflectedDual`,
  `Papers.arxiv_2502_18105.reflectedDerivVec`,
  `Papers.arxiv_2502_18105.det_eq_one_or_neg_one_of_sq_eq_one`,
  `Papers.arxiv_2502_18105.reflectedDual_pairing`,
  `Papers.arxiv_2502_18105.reflected_metric_identities`
* `Papers.arxiv_2502_18105.coordChristoffel`,
  `Papers.arxiv_2502_18105.chartMetricMatrix`,
  `Papers.arxiv_2502_18105.christoffelSymbol_eq_coordChristoffel`,
  `Papers.arxiv_2502_18105.fderiv_chartMetric_eq_coordChristoffel`
* `Papers.arxiv_2502_18105.reflectedChristoffel`,
  `Papers.arxiv_2502_18105.repaired_relatChristos`,
  `Papers.arxiv_2502_18105.relatChristos_of_deriv_r_eq_zero`,
  `Papers.arxiv_2502_18105.metricCompat_coordChristoffel`,
  `Papers.arxiv_2502_18105.metricCompat_reflected_bridge`

## Source correspondence

* `Emergence_of_Lorentz_symmetry_from_an_almost-commutative_twisted_spectral_triple.tex`
  (`arXiv:2502.18105v3`), §4.2 (`L1903–1968`, Remark `L1950–1968`).

## Formalization Notes

* In `arXiv:2502.18105v3`, Proposition `\label{RelatChristos}` (`L1937`) and Remark (`L1953`)
  treat the reflection matrix `r` as constant under coordinate differentiation (`∂_μ g_{rν κ} =
  ∂_μ g^R_{ν κ}`), omitting the `∂ r` terms `(∂_μ r^α_ν) g_{κ α} + (∂_κ r^α_ν) g_{μ α}` when `r`
  depends on `x`. `repaired_relatChristos` and `metricCompat_reflected_bridge` prove the exact
  identities unconditionally, and `relatChristos_of_deriv_r_eq_zero` recovers the displayed formula
  whenever `fderiv ℝ (fun y ↦ r y i j) x = 0`.
-/

public section

noncomputable section

open Bundle FiberBundle Matrix Module
open scoped ContDiff Manifold Matrix

namespace Papers.arxiv_2502_18105

/-! ### 1. Coordinate Partial Derivatives and Reflected Bases -/

section CoordinateChristoffel

/-- Coordinate partial derivative `∂_μ f(x) := Df(x)(e_μ)`. -/
@[expose] def partialDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}
    (f : (Fin d → ℝ) → V) (x : Fin d → ℝ) (mu : Fin d) : V :=
  fderiv ℝ f x (Pi.single mu 1)

/-- Definitional unfolding of `partialDeriv`. -/
theorem partialDeriv_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}
    (f : (Fin d → ℝ) → V) (x : Fin d → ℝ) (mu : Fin d) :
    partialDeriv f x mu = fderiv ℝ f x (Pi.single mu 1) := rfl

/-- Coordinate partial derivative of a constant function is zero. -/
@[simp] theorem partialDeriv_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}
    (c : V) (x : Fin d → ℝ) (mu : Fin d) : partialDeriv (fun _ ↦ c) x mu = 0 := by
  simp [partialDeriv_def]

/-- Linearity of `partialDeriv` over addition of differentiable functions. -/
theorem partialDeriv_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}
    {f h : (Fin d → ℝ) → V} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (mu : Fin d) :
    partialDeriv (fun y ↦ f y + h y) x mu = partialDeriv f x mu + partialDeriv h x mu := by
  simp only [partialDeriv_def, fderiv_fun_add hf hh, add_apply]

/-- Linearity of `partialDeriv` over subtraction of differentiable functions. -/
theorem partialDeriv_sub {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}
    {f h : (Fin d → ℝ) → V} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (mu : Fin d) :
    partialDeriv (fun y ↦ f y - h y) x mu = partialDeriv f x mu - partialDeriv h x mu := by
  simp only [partialDeriv_def, fderiv_fun_sub hf hh, sub_apply]

/-- Scalar-multiplication rule for `partialDeriv`. -/
theorem partialDeriv_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}
    (c : ℝ) {f : (Fin d → ℝ) → V} {x : Fin d → ℝ} (hf : DifferentiableAt ℝ f x) (mu : Fin d) :
    partialDeriv (fun y ↦ c • f y) x mu = c • partialDeriv f x mu := by
  simp only [partialDeriv_def, fderiv_fun_const_smul hf c, smul_apply]

/-- Finite-sum rule for `partialDeriv`. -/
theorem partialDeriv_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}
    {ι : Type*} (s : Finset ι) (F : ι → (Fin d → ℝ) → V) {x : Fin d → ℝ}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) (mu : Fin d) :
    partialDeriv (fun y ↦ ∑ i ∈ s, F i y) x mu = ∑ i ∈ s, partialDeriv (F i) x mu := by
  simp only [partialDeriv_def, fderiv_fun_sum hF, sum_apply]

/-- Leibniz product rule for `partialDeriv` on real-valued functions. -/
theorem partialDeriv_mul {d : ℕ} {f h : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (mu : Fin d) :
    partialDeriv (fun y ↦ f y * h y) x mu =
      partialDeriv f x mu * h x + f x * partialDeriv h x mu := by
  simp only [partialDeriv_def, fderiv_fun_mul hf hh, add_apply, smul_apply, smul_eq_mul]
  ring

/-- Any differentiable `{±1}`-valued sign function has zero coordinate partial derivatives. -/
theorem partialDeriv_causalSign_eq_zero {d : ℕ} {sig : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hsig : DifferentiableAt ℝ sig x) (hsq : ∀ y, sig y ^ 2 = 1) (mu : Fin d) :
    partialDeriv sig x mu = 0 := by
  have hprod : partialDeriv (fun y ↦ sig y * sig y) x mu = 0 := by
    have hfun : (fun y ↦ sig y * sig y) = fun _ ↦ (1 : ℝ) := funext fun y ↦ by
      simpa [sq] using hsq y
    rw [hfun, partialDeriv_const]
  rw [partialDeriv_mul hsig hsig] at hprod
  have h2 : 2 * sig x * partialDeriv sig x mu = 0 := by linarith
  have hne : sig x ≠ 0 := fun hz ↦ by
    have h1 := hsq x
    rw [hz] at h1
    norm_num at h1
  exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero hne)

/-- Reflected dual basis `dx^{r μ} = ∑ ν, r^μ_ν dx^ν`. -/
@[expose] def reflectedDual {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (r : Matrix (Fin d) (Fin d) ℝ) (dx : Fin d → V) (mu : Fin d) : V :=
  ∑ nu : Fin d, r mu nu • dx nu

/-- Definitional unfolding of `reflectedDual`. -/
theorem reflectedDual_def {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (r : Matrix (Fin d) (Fin d) ℝ) (dx : Fin d → V) (mu : Fin d) :
    reflectedDual r dx mu = ∑ nu : Fin d, r mu nu • dx nu := rfl

/-- Evaluation of `reflectedDual` at index `mu`. -/
@[simp] theorem reflectedDual_apply {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (r : Matrix (Fin d) (Fin d) ℝ) (dx : Fin d → V) (mu : Fin d) :
    reflectedDual r dx mu = ∑ nu : Fin d, r mu nu • dx nu := rfl

/-- Reflected tangent basis `∂_{r μ} = ∑ ν, r^ν_μ ∂_ν`. -/
@[expose] def reflectedDerivVec {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (r : Matrix (Fin d) (Fin d) ℝ) (dv : Fin d → V) (mu : Fin d) : V :=
  ∑ nu : Fin d, r nu mu • dv nu

/-- Definitional unfolding of `reflectedDerivVec`. -/
theorem reflectedDerivVec_def {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (r : Matrix (Fin d) (Fin d) ℝ) (dv : Fin d → V) (mu : Fin d) :
    reflectedDerivVec r dv mu = ∑ nu : Fin d, r nu mu • dv nu := rfl

/-- Evaluation of `reflectedDerivVec` at index `mu`. -/
@[simp] theorem reflectedDerivVec_apply {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (r : Matrix (Fin d) (Fin d) ℝ) (dv : Fin d → V) (mu : Fin d) :
    reflectedDerivVec r dv mu = ∑ nu : Fin d, r nu mu • dv nu := rfl

/-- Determinant of an involution matrix `r * r = 1` is `±1`. -/
theorem det_eq_one_or_neg_one_of_sq_eq_one {d : ℕ} {r : Matrix (Fin d) (Fin d) ℝ}
    (hr : r * r = 1) : r.det = 1 ∨ r.det = -1 := by
  have hdet := congrArg Matrix.det hr
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact mul_self_eq_one_iff.mp hdet

/-- Dual pairing preservation `⟨dx^{r μ}, ∂_{r ν}⟩ = δ^μ_ν` when `r² = 1`. -/
theorem reflectedDual_pairing {d : ℕ} {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (pairing : V →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    {r : Matrix (Fin d) (Fin d) ℝ} (hr : r * r = 1) (dx : Fin d → V) (dv : Fin d → W)
    (hdual : ∀ mu nu : Fin d, pairing (dx mu) (dv nu) = if mu = nu then 1 else 0)
    (mu nu : Fin d) :
    pairing (reflectedDual r dx mu) (reflectedDerivVec r dv nu) = if mu = nu then 1 else 0 := by
  simp only [reflectedDual_apply, reflectedDerivVec_apply, map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul, hdual, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_congr rfl fun kappa _ ↦ mul_comm (r kappa nu) (r mu kappa)]
  rw [← Matrix.mul_apply, hr, Matrix.one_apply]

private lemma symm_entry {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = A) (a b : Fin d) :
    A a b = A b a :=
  (congrFun (congrFun hA a) b).symm

private lemma partialDeriv_symm_entry {d : ℕ} {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {x : Fin d → ℝ} (hsymm : ∀ᶠ y in nhds x, (A y)ᵀ = A y) (a b dir : Fin d) :
    partialDeriv (fun y ↦ A y a b) x dir = partialDeriv (fun y ↦ A y b a) x dir := by
  have heq : (fun y ↦ A y a b) =ᶠ[nhds x] fun y ↦ A y b a :=
    hsymm.mono fun y hy ↦ symm_entry hy a b
  simp only [partialDeriv_def, heq.fderiv_eq]

private lemma prod_refl_symm_near {d : ℕ} {g r : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {x : Fin d → ℝ}
    (hnear : ∀ᶠ y in nhds x, r y * r y = 1 ∧ (g y)ᵀ = g y ∧ (r y)ᵀ * g y * r y = g y) :
    ∀ᶠ y in nhds x, (g y * r y)ᵀ = g y * r y :=
  hnear.mono fun y ⟨hry, hgyT, hisoy⟩ ↦ by
    have hrTg : (r y)ᵀ * g y = g y * r y := by
      calc (r y)ᵀ * g y = (r y)ᵀ * g y * (r y * r y) := by rw [hry, Matrix.mul_one]
        _ = ((r y)ᵀ * g y * r y) * r y := by simp only [Matrix.mul_assoc]
        _ = g y * r y := by rw [hisoy]
    rw [Matrix.transpose_mul, hgyT, hrTg]

private lemma sum_comm_fin {d : ℕ} (f : Fin d → Fin d → ℝ) :
    (∑ i : Fin d, ∑ j : Fin d, f i j) = ∑ j : Fin d, ∑ i : Fin d, f i j :=
  Finset.sum_comm

private theorem isUnit_det_of_isUnit_matrix {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsUnit A) : IsUnit A.det := by
  rcases hA with ⟨u, rfl⟩
  have h1 : (u : Matrix (Fin d) (Fin d) ℝ).det *
      ((u⁻¹ : Units (Matrix (Fin d) (Fin d) ℝ)) : Matrix (Fin d) (Fin d) ℝ).det = 1 := by
    rw [← Matrix.det_mul, u.mul_inv, Matrix.det_one]
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one h1)

private lemma metric_inv_contract {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
    (hGdet : IsUnit G.det) (f : Fin d → ℝ) (a : Fin d) :
    (∑ lam : Fin d, G a lam * ((2 : ℝ)⁻¹ * ∑ tau : Fin d, G⁻¹ lam tau * f tau)) =
      (2 : ℝ)⁻¹ * f a := by
  have hdelta :
      ∀ tau : Fin d, (∑ lam : Fin d, G a lam * G⁻¹ lam tau) = if a = tau then 1 else 0 :=
    fun tau ↦ by
      have hm := congrFun (congrFun (Matrix.mul_nonsing_inv G hGdet) a) tau
      simpa [Matrix.mul_apply, Matrix.one_apply] using hm
  calc (∑ lam : Fin d, G a lam * ((2 : ℝ)⁻¹ * ∑ tau : Fin d, G⁻¹ lam tau * f tau))
      = ∑ lam : Fin d, ∑ tau : Fin d, (2 : ℝ)⁻¹ * ((G a lam * G⁻¹ lam tau) * f tau) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun lam _ ↦ Finset.sum_congr rfl fun tau _ ↦ by ring
    _ = ∑ tau : Fin d, ∑ lam : Fin d, (2 : ℝ)⁻¹ * ((G a lam * G⁻¹ lam tau) * f tau) :=
        sum_comm_fin _
    _ = (2 : ℝ)⁻¹ * ∑ tau : Fin d, (∑ lam : Fin d, G a lam * G⁻¹ lam tau) * f tau := by
        simp only [Finset.mul_sum, Finset.sum_mul]
    _ = (2 : ℝ)⁻¹ * f a := by
        simp only [hdelta, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte]

/-- Dual metric and reflected-metric transformation laws:
`r * g⁻¹ * rᵀ = g⁻¹`, `g_Rᵀ = g_R`, `rᵀ * g_R * r = g_R`, `g_R⁻¹ = r * g⁻¹`, `g_R⁻¹ = g⁻¹ * rᵀ`,
and `r * g_R⁻¹ * rᵀ = g_R⁻¹`. -/
theorem reflected_metric_identities {d : ℕ} {g r : Matrix (Fin d) (Fin d) ℝ}
    (hr : r * r = 1) (hg : gᵀ = g) (hiso : rᵀ * g * r = g) (hgu : IsUnit g) :
    let g_R := g * r
    r * g⁻¹ * rᵀ = g⁻¹ ∧ g_Rᵀ = g_R ∧ rᵀ * g_R * r = g_R ∧
      g_R⁻¹ = r * g⁻¹ ∧ g_R⁻¹ = g⁻¹ * rᵀ ∧ r * g_R⁻¹ * rᵀ = g_R⁻¹ := by
  intro g_R
  have hgdet : IsUnit g.det := isUnit_det_of_isUnit_matrix hgu
  have hrT_g : rᵀ * g = g * r := by
    calc rᵀ * g = rᵀ * g * (r * r) := by rw [hr, Matrix.mul_one]
      _ = (rᵀ * g * r) * r := by simp only [Matrix.mul_assoc]
      _ = g * r := by rw [hiso]
  have hgRT : g_Rᵀ = g_R := by dsimp only [g_R]; rw [Matrix.transpose_mul, hg, hrT_g]
  have hiso_R : rᵀ * g_R * r = g_R := by
    dsimp only [g_R]
    calc rᵀ * (g * r) * r = rᵀ * g * (r * r) := by simp only [Matrix.mul_assoc]
      _ = g * r := by rw [hr, Matrix.mul_one, hrT_g]
  have hgR_inv1 : g_R⁻¹ = r * g⁻¹ := Matrix.inv_eq_right_inv (by
    dsimp only [g_R]
    calc (g * r) * (r * g⁻¹) = g * (r * r) * g⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hr, Matrix.mul_one, Matrix.mul_nonsing_inv g hgdet])
  have hgR_inv2 : g_R⁻¹ = g⁻¹ * rᵀ := by
    calc g_R⁻¹ = (g_R⁻¹)ᵀ := by rw [Matrix.transpose_nonsing_inv, hgRT]
      _ = g⁻¹ * rᵀ := by rw [hgR_inv1, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hg]
  have hdual_g : r * g⁻¹ * rᵀ = g⁻¹ := by
    calc r * g⁻¹ * rᵀ = r * (g⁻¹ * rᵀ) := Matrix.mul_assoc _ _ _
      _ = (r * r) * g⁻¹ := by rw [← hgR_inv2, hgR_inv1, ← Matrix.mul_assoc]
      _ = g⁻¹ := by rw [hr, Matrix.one_mul]
  have hdual_gR : r * g_R⁻¹ * rᵀ = g_R⁻¹ := by
    calc r * g_R⁻¹ * rᵀ = (r * r) * (g⁻¹ * rᵀ) := by rw [hgR_inv1]; simp only [Matrix.mul_assoc]
      _ = g_R⁻¹ := by rw [hr, Matrix.one_mul, hgR_inv2]
  exact ⟨hdual_g, hgRT, hiso_R, hgR_inv1, hgR_inv2, hdual_gR⟩

/-! ### 2. Coordinate Christoffel Symbols and Manifold Levi-Civita Chart Bridge -/

/-- Coordinate Christoffel symbols `Γ^λ_{μ ν}` of a coordinate metric field `g`. -/
@[expose] def coordChristoffel {d : ℕ} (g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) (lam mu nu : Fin d) : ℝ :=
  (2 : ℝ)⁻¹ * ∑ kappa : Fin d, (g x)⁻¹ lam kappa *
    (partialDeriv (fun y ↦ g y nu kappa) x mu +
     partialDeriv (fun y ↦ g y mu kappa) x nu -
     partialDeriv (fun y ↦ g y mu nu) x kappa)

/-- Definitional unfolding of `coordChristoffel`. -/
theorem coordChristoffel_def {d : ℕ} (g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) (lam mu nu : Fin d) :
    coordChristoffel g x lam mu nu =
      (2 : ℝ)⁻¹ * ∑ kappa : Fin d, (g x)⁻¹ lam kappa *
        (partialDeriv (fun y ↦ g y nu kappa) x mu +
         partialDeriv (fun y ↦ g y mu kappa) x nu -
         partialDeriv (fun y ↦ g y mu nu) x kappa) := rfl

/-- Symmetry `Γ^λ_{μ ν} = Γ^λ_{ν μ}` of coordinate Christoffel symbols. -/
theorem coordChristoffel_comm {d : ℕ} (g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) (lam mu nu : Fin d)
    (hsymm : ∀ᶠ y in nhds x, (g y)ᵀ = g y) :
    coordChristoffel g x lam mu nu = coordChristoffel g x lam nu mu := by
  simp only [coordChristoffel_def]
  congr 1
  refine Finset.sum_congr rfl fun kappa _ ↦ ?_
  rw [partialDeriv_symm_entry hsymm mu nu kappa]
  ring

section ManifoldBridge

variable {d : ℕ} {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Fin d → ℝ) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Coordinate Gram matrix of `g.chartMetric x₀` in the standard coordinate frame on
`Fin d → ℝ`. -/
@[expose] def chartMetricMatrix
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (x₀ : M) (z : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toMatrix₂ (Pi.basisFun ℝ (Fin d)) (Pi.basisFun ℝ (Fin d))
    (g.chartMetric x₀ z).toBilinForm

/-- Definitional unfolding of `chartMetricMatrix`. -/
theorem chartMetricMatrix_def
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (x₀ : M) (z : Fin d → ℝ) :
    chartMetricMatrix g x₀ z =
      LinearMap.toMatrix₂ (Pi.basisFun ℝ (Fin d)) (Pi.basisFun ℝ (Fin d))
        (g.chartMetric x₀ z).toBilinForm := rfl

/-- Entry formula `(chartMetricMatrix g x₀ z) μ ν = g.chartMetric x₀ z e_μ e_ν`. -/
@[simp] theorem chartMetricMatrix_apply
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) (x₀ : M)
    (z : Fin d → ℝ) (mu nu : Fin d) :
    chartMetricMatrix g x₀ z mu nu = g.chartMetric x₀ z (Pi.single mu 1) (Pi.single nu 1) := by
  simp [chartMetricMatrix_def, LinearMap.toMatrix₂_apply]

private theorem partialDeriv_chartMetricMatrix
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    {x₀ y : M} (hy : y ∈ (extChartAt I x₀).source)
    (hint : extChartAt I x₀ y ∈ interior (Set.range I)) (a b dir : Fin d) :
    partialDeriv (fun z ↦ chartMetricMatrix g x₀ z a b) (extChartAt I x₀ y) dir =
      fderiv ℝ (g.chartMetric x₀) (extChartAt I x₀ y)
        (Pi.single dir 1) (Pi.single a 1) (Pi.single b 1) := by
  have hd : DifferentiableAt ℝ (g.chartMetric x₀) (extChartAt I x₀ y) :=
    (g.contDiffAt_chartMetric hy hint).differentiableAt (by simp)
  simp only [partialDeriv_def, chartMetricMatrix_apply]
  exact TauCeti.fderiv_clm_apply_const_apply₂ hd (Pi.single a 1) (Pi.single b 1) (Pi.single dir 1)

/-- Bridge between `TauCeti.Manifold.christoffelSymbol` of a Levi-Civita connection and
`coordChristoffel` of the chart metric matrix. -/
theorem christoffelSymbol_eq_coordChristoffel
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    {cov : CovariantDerivative I (Fin d → ℝ) (TangentSpace I)}
    (hcov : g.IsLeviCivitaConnection cov) {x₀ y : M}
    (hy : y ∈ (extChartAt I x₀).source)
    (hint : extChartAt I x₀ y ∈ interior (Set.range I)) (lam mu nu : Fin d) :
    TauCeti.Manifold.christoffelSymbol I (Pi.basisFun ℝ (Fin d))
        (trivializationAt (Fin d → ℝ) (TangentSpace I) x₀) cov mu nu lam y =
      coordChristoffel (chartMetricMatrix g x₀) (extChartAt I x₀ y) lam mu nu := by
  rw [hcov.christoffelSymbol_eq (Pi.basisFun ℝ (Fin d)) hy hint mu nu lam,
    coordChristoffel_def]
  congr 1
  refine Finset.sum_congr rfl fun kappa _ ↦ ?_
  rw [partialDeriv_chartMetricMatrix g hy hint nu kappa mu,
    partialDeriv_chartMetricMatrix g hy hint mu kappa nu,
    partialDeriv_chartMetricMatrix g hy hint mu nu kappa]
  simp [chartMetricMatrix_def]

/-- Metric compatibility of a Levi-Civita connection in chart coordinates. -/
theorem fderiv_chartMetric_eq_coordChristoffel
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    {cov : CovariantDerivative I (Fin d → ℝ) (TangentSpace I)}
    (hcov : g.IsLeviCivitaConnection cov) {x₀ y : M}
    (hy : y ∈ (extChartAt I x₀).source)
    (hint : extChartAt I x₀ y ∈ interior (Set.range I)) (mu kappa nu : Fin d) :
    partialDeriv (fun z ↦ chartMetricMatrix g x₀ z mu kappa) (extChartAt I x₀ y) nu -
        ∑ lam : Fin d, chartMetricMatrix g x₀ (extChartAt I x₀ y) lam kappa *
          coordChristoffel (chartMetricMatrix g x₀) (extChartAt I x₀ y) lam mu nu -
        ∑ lam : Fin d, chartMetricMatrix g x₀ (extChartAt I x₀ y) mu lam *
          coordChristoffel (chartMetricMatrix g x₀) (extChartAt I x₀ y) lam kappa nu = 0 := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  let hb := Pi.basisFun ℝ (Fin d)
  have hcomp := hcov.isMetricCompatible.fderiv_chartMetric_apply hb hy hint
    (Pi.single nu 1) (Pi.single mu 1) (Pi.single kappa 1)
  have hbase : y ∈ (trivializationAt (Fin d → ℝ) (TangentSpace I) x₀).baseSet := by simpa using hy
  have htf : cov.IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).mpr hcov.torsion
  have hch : ∀ p q : Fin d,
      TauCeti.Manifold.christoffelMap hb
          (cov.isCovariantDerivativeOn
            (s := (trivializationAt (Fin d → ℝ) (TangentSpace I) x₀).baseSet))
          y (Pi.single p 1) (Pi.single q 1) =
        ∑ lam : Fin d, coordChristoffel (chartMetricMatrix g x₀) (extChartAt I x₀ y) lam p q •
          Pi.single lam (1 : ℝ) := fun p q ↦ by
    refine (hb.sum_repr _).symm.trans (Finset.sum_congr rfl fun lam _ ↦ ?_)
    have hc := TauCeti.Manifold.coord_christoffelMap_apply_basis hb
      (cov.isCovariantDerivativeOn
        (s := (trivializationAt (Fin d → ℝ) (TangentSpace I) x₀).baseSet)) hbase q p lam
    simp only [hb, Pi.basisFun_apply] at hc ⊢
    rw [← christoffelSymbol_eq_coordChristoffel g hcov hy hint lam p q,
      TauCeti.Manifold.christoffelSymbol_comm htf hb x₀ hy p q lam, ← hc]
    rfl
  rw [partialDeriv_chartMetricMatrix g hy hint mu kappa nu, hcomp]
  simp only [hb] at hch
  rw [hch mu nu, hch kappa nu]
  simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, ← chartMetricMatrix_apply]
  simp_rw [mul_comm (coordChristoffel _ _ _ _ _) _]
  ring

end ManifoldBridge

/-! ### 3. Repaired `\label{RelatChristos}` and Metric Compatibility Bridge (Remark `L1950–1968`) -/

/-- Reflected Christoffel symbols `Γ^{r λ}_{μ rν}` defined via `∇_μ (r^α_ν ∂_α)` expanded
in the reflected basis `∂_{r λ}`:
`Γ^{r λ}_{μ rν} = ∑ α, r^λ_α ∂_μ r^α_ν + ∑ β α, r^λ_β r^α_ν Γ^β_{μ α}`. -/
@[expose] def reflectedChristoffel {d : ℕ} (g r : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) (lam mu nu : Fin d) : ℝ :=
  ∑ alpha : Fin d, r x lam alpha * partialDeriv (fun y ↦ r y alpha nu) x mu +
    ∑ beta : Fin d, ∑ alpha : Fin d,
      r x lam beta * r x alpha nu * coordChristoffel g x beta mu alpha

/-- Definitional unfolding of `reflectedChristoffel`. -/
theorem reflectedChristoffel_def {d : ℕ} (g r : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) (lam mu nu : Fin d) :
    reflectedChristoffel g r x lam mu nu =
      ∑ alpha : Fin d, r x lam alpha * partialDeriv (fun y ↦ r y alpha nu) x mu +
        ∑ beta : Fin d, ∑ alpha : Fin d,
          r x lam beta * r x alpha nu * coordChristoffel g x beta mu alpha := rfl

private lemma sum_three_swap_23 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, f a b c) = ∑ c : γ, ∑ a : α, ∑ b : β, f a b c := by
  calc (∑ a : α, ∑ b : β, ∑ c : γ, f a b c)
      = ∑ a : α, ∑ c : γ, ∑ b : β, f a b c := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c : γ, ∑ a : α, ∑ b : β, f a b c := Finset.sum_comm

/-- Unconditional relation between the reflected Christoffel symbols `Γ^{r λ}_{μ rν}` of `g` and
the Christoffel symbols `Γ^λ_{R, μ ν}` of `g_R = g r` for any entrywise differentiable metric `g`
and reflection `r` satisfying `r² = 1`, `gᵀ = g`, `rᵀ g r = g` near `x`, and `IsUnit (g x)`:
`Γ^{r λ}_{μ rν} = Γ^λ_{R, μ ν} + (1/2) ∑ κ, g_R⁻¹ λ κ * (∑ α, r^α_ν ∂_α g_{μκ} - ∂_ν g_{R, μκ}
  + ∑ α, (∂_μ r^α_ν) g_{κα} + ∑ α, (∂_κ r^α_ν) g_{μα})`. -/
theorem repaired_relatChristos {d : ℕ} {g r : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {x : Fin d → ℝ}
    (hg_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ g y i j) x)
    (hr_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ r y i j) x)
    (hnear : ∀ᶠ y in nhds x, r y * r y = 1 ∧ (g y)ᵀ = g y ∧ (r y)ᵀ * g y * r y = g y)
    (hgu : IsUnit (g x)) (lam mu nu : Fin d) :
    let g_R : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun y ↦ g y * r y
    reflectedChristoffel g r x lam mu nu =
      coordChristoffel g_R x lam mu nu +
        (2 : ℝ)⁻¹ * ∑ kappa : Fin d, (g_R x)⁻¹ lam kappa *
          (∑ alpha : Fin d, r x alpha nu * partialDeriv (fun y ↦ g y mu kappa) x alpha -
            partialDeriv (fun y ↦ g_R y mu kappa) x nu +
            ∑ alpha : Fin d, partialDeriv (fun y ↦ r y alpha nu) x mu * g x kappa alpha +
            ∑ alpha : Fin d, partialDeriv (fun y ↦ r y alpha nu) x kappa * g x mu alpha) := by
  intro g_R
  obtain ⟨hrx, hgxT, hisox⟩ := hnear.self_of_nhds
  obtain ⟨_, _, _, hgR_inv, _, _⟩ := reflected_metric_identities hrx hgxT hisox hgu
  have hgdet : IsUnit (g x).det := isUnit_det_of_isUnit_matrix hgu
  have hg_symm_near : ∀ᶠ y in nhds x, (g y)ᵀ = g y := hnear.mono fun _ h ↦ h.2.1
  have hgR_symm_near : ∀ᶠ y in nhds x, (g_R y)ᵀ = g_R y := prod_refl_symm_near hnear
  have hd_gR : ∀ a b dir, partialDeriv (fun y ↦ g_R y a b) x dir =
      ∑ alpha : Fin d, partialDeriv (fun y ↦ g y b alpha) x dir * r x alpha a +
        ∑ alpha : Fin d, g x b alpha * partialDeriv (fun y ↦ r y alpha a) x dir := by
    intro a b dir
    have hgR_entry :
        (fun y ↦ g_R y a b) =ᶠ[nhds x] fun y ↦ ∑ alpha : Fin d, g y b alpha * r y alpha a :=
      hgR_symm_near.mono fun y hsym ↦ (symm_entry hsym a b).trans Matrix.mul_apply
    have hfd : partialDeriv (fun y ↦ g_R y a b) x dir =
        partialDeriv (fun y ↦ ∑ alpha : Fin d, g y b alpha * r y alpha a) x dir := by
      simp only [partialDeriv_def, hgR_entry.fderiv_eq]
    rw [hfd, partialDeriv_sum Finset.univ (fun alpha y ↦ g y b alpha * r y alpha a)
      (fun alpha _ ↦ (hg_diff b alpha).mul (hr_diff alpha a)) dir, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun alpha _ ↦
      partialDeriv_mul (hg_diff b alpha) (hr_diff alpha a) dir
  have h1 : ∀ kappa,
      (∑ alpha : Fin d, r x alpha nu * partialDeriv (fun y ↦ g y alpha kappa) x mu) =
        partialDeriv (fun y ↦ g_R y nu kappa) x mu -
          ∑ alpha : Fin d, partialDeriv (fun y ↦ r y alpha nu) x mu * g x kappa alpha :=
    fun kappa ↦ by
      have hd := hd_gR nu kappa mu
      have hs1 :
          (∑ alpha : Fin d, partialDeriv (fun y ↦ g y kappa alpha) x mu * r x alpha nu) =
            ∑ alpha : Fin d, r x alpha nu * partialDeriv (fun y ↦ g y alpha kappa) x mu :=
        Finset.sum_congr rfl fun alpha _ ↦ by
          rw [partialDeriv_symm_entry hg_symm_near kappa alpha mu, mul_comm]
      have hs2 :
          (∑ alpha : Fin d, g x kappa alpha * partialDeriv (fun y ↦ r y alpha nu) x mu) =
            ∑ alpha : Fin d, partialDeriv (fun y ↦ r y alpha nu) x mu * g x kappa alpha :=
        Finset.sum_congr rfl fun alpha _ ↦ mul_comm _ _
      rw [hs1, hs2] at hd
      linarith
  have h2 : ∀ kappa,
      (∑ alpha : Fin d, r x alpha nu * partialDeriv (fun y ↦ g y mu alpha) x kappa) =
        partialDeriv (fun y ↦ g_R y mu nu) x kappa -
          ∑ alpha : Fin d, partialDeriv (fun y ↦ r y alpha nu) x kappa * g x mu alpha :=
    fun kappa ↦ by
      have hd := hd_gR nu mu kappa
      have hs1 :
          (∑ alpha : Fin d, partialDeriv (fun y ↦ g y mu alpha) x kappa * r x alpha nu) =
            ∑ alpha : Fin d, r x alpha nu * partialDeriv (fun y ↦ g y mu alpha) x kappa :=
        Finset.sum_congr rfl fun alpha _ ↦ mul_comm _ _
      have hs2 :
          (∑ alpha : Fin d, g x mu alpha * partialDeriv (fun y ↦ r y alpha nu) x kappa) =
            ∑ alpha : Fin d, partialDeriv (fun y ↦ r y alpha nu) x kappa * g x mu alpha :=
        Finset.sum_congr rfl fun alpha _ ↦ mul_comm _ _
      rw [hs1, hs2, ← partialDeriv_symm_entry hgR_symm_near mu nu kappa] at hd
      linarith
  have hginv_g : ∀ alpha : Fin d,
      (∑ kappa : Fin d, (g_R x)⁻¹ lam kappa * g x kappa alpha) = r x lam alpha := fun alpha ↦ by
    rw [hgR_inv, ← Matrix.mul_apply, Matrix.mul_assoc, Matrix.nonsing_inv_mul (g x) hgdet,
      Matrix.mul_one]
  have hT1_rewrite :
      (∑ alpha : Fin d, r x lam alpha * partialDeriv (fun y ↦ r y alpha nu) x mu) =
        ∑ kappa : Fin d, (g_R x)⁻¹ lam kappa *
          ∑ alpha : Fin d, partialDeriv (fun y ↦ r y alpha nu) x mu * g x kappa alpha := by
    simp only [← hginv_g, Finset.sum_mul, Finset.mul_sum]
    rw [sum_comm_fin]
    exact Finset.sum_congr rfl fun kappa _ ↦ Finset.sum_congr rfl fun alpha _ ↦ by ring
  have hT2_rewrite :
      (∑ beta : Fin d, ∑ alpha : Fin d,
          r x lam beta * r x alpha nu * coordChristoffel g x beta mu alpha) =
        (2 : ℝ)⁻¹ * ∑ kappa : Fin d, (g_R x)⁻¹ lam kappa *
          (∑ alpha : Fin d, r x alpha nu * partialDeriv (fun y ↦ g y alpha kappa) x mu +
            ∑ alpha : Fin d, r x alpha nu * partialDeriv (fun y ↦ g y mu kappa) x alpha -
            ∑ alpha : Fin d, r x alpha nu * partialDeriv (fun y ↦ g y mu alpha) x kappa) := by
    calc _ = ∑ beta : Fin d, ∑ alpha : Fin d, ∑ kappa : Fin d,
            (2 : ℝ)⁻¹ * ((r x lam beta * (g x)⁻¹ beta kappa) *
              (r x alpha nu * (partialDeriv (fun y ↦ g y alpha kappa) x mu +
                partialDeriv (fun y ↦ g y mu kappa) x alpha -
                partialDeriv (fun y ↦ g y mu alpha) x kappa))) := by
          simp only [coordChristoffel_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun beta _ ↦ Finset.sum_congr rfl fun alpha _ ↦
            Finset.sum_congr rfl fun kappa _ ↦ by ring
      _ = ∑ kappa : Fin d, ∑ beta : Fin d, ∑ alpha : Fin d, _ := sum_three_swap_23 _
      _ = (2 : ℝ)⁻¹ * ∑ kappa : Fin d, (g_R x)⁻¹ lam kappa *
            (∑ alpha : Fin d, r x alpha nu * partialDeriv (fun y ↦ g y alpha kappa) x mu +
              ∑ alpha : Fin d, r x alpha nu * partialDeriv (fun y ↦ g y mu kappa) x alpha -
              ∑ alpha : Fin d, r x alpha nu * partialDeriv (fun y ↦ g y mu alpha) x kappa) := by
          have hgR_entry_inv : ∀ kappa,
              (∑ beta : Fin d, r x lam beta * (g x)⁻¹ beta kappa) = (g_R x)⁻¹ lam kappa :=
            fun kappa ↦ by rw [hgR_inv]; exact Matrix.mul_apply.symm
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun kappa _ ↦ ?_
          rw [← hgR_entry_inv kappa, sum_comm_fin]
          simp only [Finset.sum_mul, Finset.mul_sum, mul_add, mul_sub,
            Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [reflectedChristoffel_def, hT2_rewrite]
  have hcombine :
      (∑ alpha : Fin d, r x lam alpha * partialDeriv (fun y ↦ r y alpha nu) x mu) =
        (2 : ℝ)⁻¹ * ∑ kappa : Fin d, (g_R x)⁻¹ lam kappa *
          (2 * ∑ alpha : Fin d, partialDeriv (fun y ↦ r y alpha nu) x mu * g x kappa alpha) := by
    rw [hT1_rewrite]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun kappa _ ↦ Finset.sum_congr rfl fun alpha _ ↦ by ring
  conv_lhs => lhs; rw [hcombine]
  rw [← mul_add, ← Finset.sum_add_distrib, coordChristoffel_def, ← mul_add,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun kappa _ ↦ ?_
  rw [← mul_add, ← mul_add, h1 kappa, h2 kappa]
  congr 1
  ring

/-- Locally-constant specialization of `repaired_relatChristos` when
`fderiv ℝ (fun y ↦ r y i j) x` vanishes: all `∂ r` terms drop out, leaving only
`(1/2) g_R^{λ κ} (∂_{r ν} g_{μ κ} - ∂_ν g^R_{μ κ})`. -/
theorem relatChristos_of_deriv_r_eq_zero {d : ℕ} {g r : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {x : Fin d → ℝ}
    (hg_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ g y i j) x)
    (hr_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ r y i j) x)
    (hr_deriv : ∀ i j, fderiv ℝ (fun y ↦ r y i j) x = 0)
    (hnear : ∀ᶠ y in nhds x, r y * r y = 1 ∧ (g y)ᵀ = g y ∧ (r y)ᵀ * g y * r y = g y)
    (hgu : IsUnit (g x)) (lam mu nu : Fin d) :
    let g_R : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun y ↦ g y * r y
    reflectedChristoffel g r x lam mu nu =
      coordChristoffel g_R x lam mu nu +
        (2 : ℝ)⁻¹ * ∑ kappa : Fin d, (g_R x)⁻¹ lam kappa *
          (∑ alpha : Fin d, r x alpha nu * partialDeriv (fun y ↦ g y mu kappa) x alpha -
            partialDeriv (fun y ↦ g_R y mu kappa) x nu) := by
  intro g_R
  have hrep := repaired_relatChristos hg_diff hr_diff hnear hgu lam mu nu
  have hzero : ∀ i j dir, partialDeriv (fun y ↦ r y i j) x dir = 0 := fun i j dir ↦ by
    simp only [partialDeriv_def, hr_deriv i j, zero_apply]
  simpa only [hzero, zero_mul, Finset.sum_const_zero, add_zero] using hrep

/-- Unconditional metric compatibility of coordinate Christoffel symbols `coordChristoffel G`
for any symmetric invertible coordinate metric `G`. -/
theorem metricCompat_coordChristoffel {d : ℕ} (G : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    {x : Fin d → ℝ} (hsymm : ∀ᶠ y in nhds x, (G y)ᵀ = G y) (hGu : IsUnit (G x))
    (mu kappa nu : Fin d) :
    partialDeriv (fun y ↦ G y mu kappa) x nu -
        ∑ lam : Fin d, G x lam kappa * coordChristoffel G x lam mu nu -
        ∑ lam : Fin d, G x mu lam * coordChristoffel G x lam kappa nu = 0 := by
  have hGdet : IsUnit (G x).det := isUnit_det_of_isUnit_matrix hGu
  have hGx_symm : ∀ a b, G x a b = G x b a := fun a b ↦ symm_entry hsymm.self_of_nhds a b
  have hcontract : ∀ a p q : Fin d,
      (∑ lam : Fin d, G x a lam * coordChristoffel G x lam p q) =
        (2 : ℝ)⁻¹ * (partialDeriv (fun y ↦ G y q a) x p +
          partialDeriv (fun y ↦ G y p a) x q -
          partialDeriv (fun y ↦ G y p q) x a) := fun a p q ↦ by
    simpa only [coordChristoffel_def] using metric_inv_contract hGdet _ a
  have hsum1 :
      (∑ lam : Fin d, G x lam kappa * coordChristoffel G x lam mu nu) =
        (2 : ℝ)⁻¹ * (partialDeriv (fun y ↦ G y nu kappa) x mu +
          partialDeriv (fun y ↦ G y mu kappa) x nu -
          partialDeriv (fun y ↦ G y mu nu) x kappa) := by
    rw [Finset.sum_congr rfl (fun lam _ ↦ by rw [hGx_symm lam kappa])]
    exact hcontract kappa mu nu
  rw [hsum1, hcontract mu kappa nu, partialDeriv_symm_entry hsymm nu kappa mu,
    partialDeriv_symm_entry hsymm kappa mu nu, partialDeriv_symm_entry hsymm mu nu kappa]
  ring

/-- Reflected metric-compatibility bridge: contracting the metric-compatibility relation of `g`
against `r^α_ν` and expressing the result in terms of `reflectedChristoffel` and `g_R = g r`
yields the exact identity retaining both `∂ r` terms. -/
theorem metricCompat_reflected_bridge {d : ℕ}
    {g r : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {x : Fin d → ℝ}
    (hg_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ g y i j) x)
    (hr_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ r y i j) x)
    (hnear : ∀ᶠ y in nhds x, r y * r y = 1 ∧ (g y)ᵀ = g y ∧ (r y)ᵀ * g y * r y = g y)
    (hgu : IsUnit (g x)) (mu kappa nu : Fin d) :
    let g_R : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun y ↦ g y * r y
    ∑ alpha : Fin d, r x alpha nu * partialDeriv (fun y ↦ g y mu kappa) x alpha -
        ∑ lam : Fin d, g_R x lam kappa * reflectedChristoffel g r x lam mu nu -
        ∑ lam : Fin d, g_R x mu lam * reflectedChristoffel g r x lam kappa nu +
        ∑ alpha : Fin d, partialDeriv (fun y ↦ r y alpha nu) x mu * g x kappa alpha +
        ∑ alpha : Fin d, partialDeriv (fun y ↦ r y alpha nu) x kappa * g x mu alpha = 0 := by
  intro g_R
  obtain ⟨hrx, hgxT, hisox⟩ := hnear.self_of_nhds
  obtain ⟨_, hgRxT, _, _, _, _⟩ := reflected_metric_identities hrx hgxT hisox hgu
  have hrdet : IsUnit (r x).det :=
    isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one
      (by rw [← Matrix.det_mul, hrx, Matrix.det_one]))
  have hgR_det : IsUnit (g_R x).det := by
    dsimp only [g_R]
    rw [Matrix.det_mul]
    exact (isUnit_det_of_isUnit_matrix hgu).mul hrdet
  have hg_symm_near : ∀ᶠ y in nhds x, (g y)ᵀ = g y := hnear.mono fun _ h ↦ h.2.1
  have hgR_symm_near : ∀ᶠ y in nhds x, (g_R y)ᵀ = g_R y := prod_refl_symm_near hnear
  have hgRx_unit : IsUnit (g_R x) :=
    ⟨⟨g_R x, (g_R x)⁻¹, Matrix.mul_nonsing_inv _ hgR_det, Matrix.nonsing_inv_mul _ hgR_det⟩, rfl⟩
  have hmc := metricCompat_coordChristoffel g_R hgR_symm_near hgRx_unit mu kappa nu
  have hsum_contract : ∀ p q : Fin d,
      (∑ lam : Fin d, g_R x p lam * reflectedChristoffel g r x lam q nu) =
        ∑ lam : Fin d, g_R x p lam * coordChristoffel g_R x lam q nu +
          (2 : ℝ)⁻¹ * (∑ alpha : Fin d, r x alpha nu * partialDeriv (fun y ↦ g y q p) x alpha -
            partialDeriv (fun y ↦ g_R y q p) x nu +
            ∑ alpha : Fin d, partialDeriv (fun y ↦ r y alpha nu) x q * g x p alpha +
            ∑ alpha : Fin d, partialDeriv (fun y ↦ r y alpha nu) x p * g x q alpha) :=
    fun p q ↦ by
      have hstep : ∀ lam, g_R x p lam * reflectedChristoffel g r x lam q nu =
          g_R x p lam * coordChristoffel g_R x lam q nu +
            g_R x p lam * ((2 : ℝ)⁻¹ * ∑ tau : Fin d, (g_R x)⁻¹ lam tau *
              (∑ alpha : Fin d, r x alpha nu * partialDeriv (fun y ↦ g y q tau) x alpha -
                partialDeriv (fun y ↦ g_R y q tau) x nu +
                ∑ alpha : Fin d, partialDeriv (fun y ↦ r y alpha nu) x q * g x tau alpha +
                ∑ alpha : Fin d, partialDeriv (fun y ↦ r y alpha nu) x tau * g x q alpha)) :=
        fun lam ↦ by
          have hr := repaired_relatChristos hg_diff hr_diff hnear hgu lam q nu
          dsimp only at hr
          rw [hr, mul_add]
      simp only [hstep, Finset.sum_add_distrib]
      congr 1
      exact metric_inv_contract hgR_det _ p
  have hs1 := hsum_contract kappa mu
  have hs2 := hsum_contract mu kappa
  have hswap1 :
      (∑ lam : Fin d, g_R x kappa lam * reflectedChristoffel g r x lam mu nu) =
        ∑ lam : Fin d, g_R x lam kappa * reflectedChristoffel g r x lam mu nu :=
    Finset.sum_congr rfl fun lam _ ↦
      congrArg (· * reflectedChristoffel g r x lam mu nu) (symm_entry hgRxT kappa lam)
  have hswap2 :
      (∑ lam : Fin d, g_R x kappa lam * coordChristoffel g_R x lam mu nu) =
        ∑ lam : Fin d, g_R x lam kappa * coordChristoffel g_R x lam mu nu :=
    Finset.sum_congr rfl fun lam _ ↦
      congrArg (· * coordChristoffel g_R x lam mu nu) (symm_entry hgRxT kappa lam)
  have hswap3 :
      (∑ alpha : Fin d, r x alpha nu * partialDeriv (fun y ↦ g y kappa mu) x alpha) =
        ∑ alpha : Fin d, r x alpha nu * partialDeriv (fun y ↦ g y mu kappa) x alpha :=
    Finset.sum_congr rfl fun alpha _ ↦
      congrArg (r x alpha nu * ·) (partialDeriv_symm_entry hg_symm_near kappa mu alpha)
  have hswap4 :
      partialDeriv (fun y ↦ g_R y kappa mu) x nu = partialDeriv (fun y ↦ g_R y mu kappa) x nu :=
    partialDeriv_symm_entry hgR_symm_near kappa mu nu
  linarith [hmc, hs1, hs2, hswap1, hswap2, hswap3, hswap4]

end CoordinateChristoffel

end Papers.arxiv_2502_18105
