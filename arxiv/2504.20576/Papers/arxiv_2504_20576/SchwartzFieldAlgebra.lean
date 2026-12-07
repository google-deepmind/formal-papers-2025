module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaia Marangon, Antonio Ponno, Lorenzo
   Zanelli, "From Klein-Gordon-Wave to Schrödinger-Wave: a Normal Form Approach",
   arXiv:2504.20576 (v2), https://arxiv.org/abs/2504.20576, DOI:
   https://doi.org/10.1088/1751-8121/ae31c4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Schwartz Field Phase Spaces, Differential Algebra, and Green's Identity

This module establishes the Schwartz-space field carriers, pointwise differential algebra,
orthonormal-basis-invariant Euclidean gradient dot products, and Green's identity under standard
Lean axioms for the Hamiltonian normal-form analysis of the Klein--Gordon--Wave system
(`arXiv:2504.20576v2`, Marangon, Ponno, and Zanelli).

## Main declarations

- `Papers.«arxiv-2504.20576».Space3`, `Papers.«arxiv-2504.20576».RealFieldPhaseSpace`,
  `Papers.«arxiv-2504.20576».BirkhoffPhaseSpace`
- `Papers.«arxiv-2504.20576».schwartzMul`, `Papers.«arxiv-2504.20576».ofRealSchwartz`,
  `Papers.«arxiv-2504.20576».reSchwartz`, `Papers.«arxiv-2504.20576».imSchwartz`,
  `Papers.«arxiv-2504.20576».conjSchwartz`
- `Papers.«arxiv-2504.20576».gradDot`, `Papers.«arxiv-2504.20576».laplacian_schwartzMul`,
  `Papers.«arxiv-2504.20576».integral_gradDot_eq_neg_integral_mul_laplacian`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.20576v2`):
- Section 2 (`\label{sec:model}`, `\eqref{eq:Heps}`, `\eqref{eq:HpertuIniziale}`): real and
  complex Birkhoff field phase spaces, gradient inner products, and integration by parts on
  rapidly decaying smooth fields.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_20576

open MeasureTheory
open scoped SchwartzMap LineDeriv Laplacian

/-- Three-dimensional Euclidean space `ℝ³` equipped with its standard `L²` inner product. -/
abbrev Space3 := EuclideanSpace ℝ (Fin 3)

/-- Real canonical field phase space `𝓢(E, ℝ)⁴` representing `(u, p_u, ϕ, p_ϕ)`. -/
abbrev RealFieldPhaseSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  𝓢(E, ℝ) × 𝓢(E, ℝ) × 𝓢(E, ℝ) × 𝓢(E, ℝ)

/-- Complex Birkhoff field phase space `𝓢(E, ℂ) × 𝓢(E, ℝ) × 𝓢(E, ℝ)` representing `(ψ, ϕ, p_ϕ)`,
with conjugate massive variable `ψ* = conjSchwartz ψ`. -/
abbrev BirkhoffPhaseSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  𝓢(E, ℂ) × 𝓢(E, ℝ) × 𝓢(E, ℝ)

section SchwartzAlgebra

variable {E 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [RCLike 𝕜]

/-- Pointwise multiplication of scalar-valued Schwartz functions on `E`. -/
def schwartzMul (f g : 𝓢(E, 𝕜)) : 𝓢(E, 𝕜) :=
  SchwartzMap.pairing (ContinuousLinearMap.mul 𝕜 𝕜) f g

theorem schwartzMul_def (f g : 𝓢(E, 𝕜)) :
    schwartzMul f g = SchwartzMap.pairing (ContinuousLinearMap.mul 𝕜 𝕜) f g := by rfl

@[simp, grind =]
theorem schwartzMul_apply (f g : 𝓢(E, 𝕜)) (x : E) : schwartzMul f g x = f x * g x := by rfl

@[simp] theorem schwartzMul_zero (f : 𝓢(E, 𝕜)) : schwartzMul f 0 = 0 := by ext x; simp
@[simp] theorem zero_schwartzMul (f : 𝓢(E, 𝕜)) : schwartzMul 0 f = 0 := by ext x; simp
@[simp] theorem schwartzMul_neg (f g : 𝓢(E, 𝕜)) : schwartzMul f (-g) = -schwartzMul f g := by
  ext x; simp
@[simp] theorem neg_schwartzMul (f g : 𝓢(E, 𝕜)) : schwartzMul (-f) g = -schwartzMul f g := by
  ext x; simp
theorem schwartzMul_add (f g h : 𝓢(E, 𝕜)) :
    schwartzMul f (g + h) = schwartzMul f g + schwartzMul f h := by ext x; simp [mul_add]
theorem add_schwartzMul (f g h : 𝓢(E, 𝕜)) :
    schwartzMul (f + g) h = schwartzMul f h + schwartzMul g h := by ext x; simp [add_mul]
theorem schwartzMul_sub (f g h : 𝓢(E, 𝕜)) :
    schwartzMul f (g - h) = schwartzMul f g - schwartzMul f h := by ext x; simp [mul_sub]
theorem sub_schwartzMul (f g h : 𝓢(E, 𝕜)) :
    schwartzMul (f - g) h = schwartzMul f h - schwartzMul g h := by ext x; simp [sub_mul]
theorem schwartzMul_smul (c : 𝕜) (f g : 𝓢(E, 𝕜)) :
    schwartzMul f (c • g) = c • schwartzMul f g := by ext x; simp [mul_left_comm]
theorem smul_schwartzMul (c : 𝕜) (f g : 𝓢(E, 𝕜)) :
    schwartzMul (c • f) g = c • schwartzMul f g := by ext x; simp [mul_assoc]
theorem schwartzMul_real_smul (r : ℝ) (f g : 𝓢(E, 𝕜)) :
    schwartzMul f (r • g) = r • schwartzMul f g := by
  ext x; simp [RCLike.real_smul_eq_coe_mul, mul_left_comm]
theorem real_smul_schwartzMul (r : ℝ) (f g : 𝓢(E, 𝕜)) :
    schwartzMul (r • f) g = r • schwartzMul f g := by
  ext x; simp [RCLike.real_smul_eq_coe_mul, mul_assoc]
theorem schwartzMul_comm (f g : 𝓢(E, 𝕜)) : schwartzMul f g = schwartzMul g f := by
  ext x; simp [mul_comm]
theorem schwartzMul_assoc (f g h : 𝓢(E, 𝕜)) :
    schwartzMul (schwartzMul f g) h = schwartzMul f (schwartzMul g h) := by
  ext x; simp [mul_assoc]

/-- Leibniz product rule for directional derivatives on Schwartz space. -/
theorem lineDerivOp_schwartzMul (v : E) (f g : 𝓢(E, 𝕜)) :
    ∂_{v} (schwartzMul f g) = schwartzMul (∂_{v} f) g + schwartzMul f (∂_{v} g) := by
  ext x
  have hmul : HasFDerivAt (fun y ↦ f y * g y)
      (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
    (f.hasFDerivAt x).mul (g.hasFDerivAt x)
  have hfun : (⇑(schwartzMul f g) : E → 𝕜) = fun y ↦ f y * g y := rfl
  simp only [add_apply, schwartzMul_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, hfun,
    hmul.fderiv, smul_apply, smul_eq_mul]
  ring

/-- Continuous ℝ-linear embedding of real-valued Schwartz functions into complex-valued Schwartz
functions. -/
def ofRealSchwartz (f : 𝓢(E, ℝ)) : 𝓢(E, ℂ) := f.postcompCLM Complex.ofRealCLM

theorem ofRealSchwartz_def (f : 𝓢(E, ℝ)) :
    ofRealSchwartz f = f.postcompCLM Complex.ofRealCLM := by rfl

@[simp, grind =]
theorem ofRealSchwartz_apply (f : 𝓢(E, ℝ)) (x : E) : ofRealSchwartz f x = (f x : ℂ) := by rfl

/-- Continuity of `ofRealSchwartz` in the Schwartz topology. -/
theorem continuous_ofRealSchwartz : Continuous (ofRealSchwartz (E := E)) := by
  exact (SchwartzMap.postcompCLM Complex.ofRealCLM).continuous

@[simp] theorem ofRealSchwartz_zero : ofRealSchwartz (0 : 𝓢(E, ℝ)) = 0 := by ext x; simp
@[simp] theorem ofRealSchwartz_neg (f : 𝓢(E, ℝ)) :
    ofRealSchwartz (-f) = -ofRealSchwartz f := by ext x; simp
theorem ofRealSchwartz_add (f g : 𝓢(E, ℝ)) :
    ofRealSchwartz (f + g) = ofRealSchwartz f + ofRealSchwartz g := by ext x; simp
theorem ofRealSchwartz_sub (f g : 𝓢(E, ℝ)) :
    ofRealSchwartz (f - g) = ofRealSchwartz f - ofRealSchwartz g := by ext x; simp
theorem ofRealSchwartz_smul (r : ℝ) (f : 𝓢(E, ℝ)) :
    ofRealSchwartz (r • f) = r • ofRealSchwartz f := by ext x; simp [Complex.real_smul]
theorem ofRealSchwartz_schwartzMul (f g : 𝓢(E, ℝ)) :
    ofRealSchwartz (schwartzMul f g) = schwartzMul (ofRealSchwartz f) (ofRealSchwartz g) := by
  ext x; simp
theorem ofRealSchwartz_injective : Function.Injective (ofRealSchwartz (E := E)) := fun _ _ h ↦
  SchwartzMap.ext fun x ↦ Complex.ofReal_injective (congrArg (· x) h)

/-- Real-part projection on complex-valued Schwartz functions. -/
def reSchwartz (f : 𝓢(E, ℂ)) : 𝓢(E, ℝ) := f.postcompCLM Complex.reCLM

theorem reSchwartz_def (f : 𝓢(E, ℂ)) : reSchwartz f = f.postcompCLM Complex.reCLM := by rfl

@[simp, grind =]
theorem reSchwartz_apply (f : 𝓢(E, ℂ)) (x : E) : reSchwartz f x = (f x).re := by rfl

/-- Continuity of `reSchwartz` in the Schwartz topology. -/
theorem continuous_reSchwartz : Continuous (reSchwartz (E := E)) := by
  exact (SchwartzMap.postcompCLM Complex.reCLM).continuous

@[simp] theorem reSchwartz_zero : reSchwartz (0 : 𝓢(E, ℂ)) = 0 := by ext x; simp
@[simp] theorem reSchwartz_neg (f : 𝓢(E, ℂ)) : reSchwartz (-f) = -reSchwartz f := by ext x; simp
@[simp] theorem reSchwartz_ofRealSchwartz (f : 𝓢(E, ℝ)) :
    reSchwartz (ofRealSchwartz f) = f := by ext x; simp
theorem reSchwartz_add (f g : 𝓢(E, ℂ)) :
    reSchwartz (f + g) = reSchwartz f + reSchwartz g := by ext x; simp
theorem reSchwartz_sub (f g : 𝓢(E, ℂ)) :
    reSchwartz (f - g) = reSchwartz f - reSchwartz g := by ext x; simp
theorem reSchwartz_real_smul (r : ℝ) (f : 𝓢(E, ℂ)) :
    reSchwartz (r • f) = r • reSchwartz f := by ext x; simp

/-- Imaginary-part projection on complex-valued Schwartz functions. -/
def imSchwartz (f : 𝓢(E, ℂ)) : 𝓢(E, ℝ) := f.postcompCLM Complex.imCLM

theorem imSchwartz_def (f : 𝓢(E, ℂ)) : imSchwartz f = f.postcompCLM Complex.imCLM := by rfl

@[simp, grind =]
theorem imSchwartz_apply (f : 𝓢(E, ℂ)) (x : E) : imSchwartz f x = (f x).im := by rfl

/-- Continuity of `imSchwartz` in the Schwartz topology. -/
theorem continuous_imSchwartz : Continuous (imSchwartz (E := E)) := by
  exact (SchwartzMap.postcompCLM Complex.imCLM).continuous

@[simp] theorem imSchwartz_zero : imSchwartz (0 : 𝓢(E, ℂ)) = 0 := by ext x; simp
@[simp] theorem imSchwartz_neg (f : 𝓢(E, ℂ)) : imSchwartz (-f) = -imSchwartz f := by ext x; simp
@[simp] theorem imSchwartz_ofRealSchwartz (f : 𝓢(E, ℝ)) :
    imSchwartz (ofRealSchwartz f) = 0 := by ext x; simp
theorem imSchwartz_add (f g : 𝓢(E, ℂ)) :
    imSchwartz (f + g) = imSchwartz f + imSchwartz g := by ext x; simp
theorem imSchwartz_sub (f g : 𝓢(E, ℂ)) :
    imSchwartz (f - g) = imSchwartz f - imSchwartz g := by ext x; simp
theorem imSchwartz_real_smul (r : ℝ) (f : 𝓢(E, ℂ)) :
    imSchwartz (r • f) = r • imSchwartz f := by ext x; simp
theorem ofRealSchwartz_reSchwartz_add_I_smul_imSchwartz (f : 𝓢(E, ℂ)) :
    ofRealSchwartz (reSchwartz f) + Complex.I • ofRealSchwartz (imSchwartz f) = f := by
  ext x; simp [mul_comm Complex.I]

/-- Pointwise complex conjugation on complex-valued Schwartz functions. -/
def conjSchwartz (f : 𝓢(E, ℂ)) : 𝓢(E, ℂ) := f.postcompCLM Complex.conjCLE.toContinuousLinearMap

theorem conjSchwartz_def (f : 𝓢(E, ℂ)) :
    conjSchwartz f = f.postcompCLM Complex.conjCLE.toContinuousLinearMap := by rfl

@[simp, grind =]
theorem conjSchwartz_apply (f : 𝓢(E, ℂ)) (x : E) : conjSchwartz f x = star (f x) := by rfl

/-- Continuity of `conjSchwartz` in the Schwartz topology. -/
theorem continuous_conjSchwartz : Continuous (conjSchwartz (E := E)) := by
  exact (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap).continuous

@[simp] theorem conjSchwartz_conjSchwartz (f : 𝓢(E, ℂ)) :
    conjSchwartz (conjSchwartz f) = f := by ext x; simp
@[simp] theorem conjSchwartz_zero : conjSchwartz (0 : 𝓢(E, ℂ)) = 0 := by ext x; simp
@[simp] theorem conjSchwartz_neg (f : 𝓢(E, ℂ)) :
    conjSchwartz (-f) = -conjSchwartz f := by ext x; simp
@[simp] theorem conjSchwartz_ofRealSchwartz (f : 𝓢(E, ℝ)) :
    conjSchwartz (ofRealSchwartz f) = ofRealSchwartz f := by ext x; simp
theorem conjSchwartz_add (f g : 𝓢(E, ℂ)) :
    conjSchwartz (f + g) = conjSchwartz f + conjSchwartz g := by ext x; simp
theorem conjSchwartz_sub (f g : 𝓢(E, ℂ)) :
    conjSchwartz (f - g) = conjSchwartz f - conjSchwartz g := by ext x; simp
theorem conjSchwartz_smul (c : ℂ) (f : 𝓢(E, ℂ)) :
    conjSchwartz (c • f) = star c • conjSchwartz f := by ext x; simp
theorem conjSchwartz_real_smul (r : ℝ) (f : 𝓢(E, ℂ)) :
    conjSchwartz (r • f) = r • conjSchwartz f := by ext x; simp [Complex.real_smul]
theorem conjSchwartz_schwartzMul (f g : 𝓢(E, ℂ)) :
    conjSchwartz (schwartzMul f g) = schwartzMul (conjSchwartz f) (conjSchwartz g) := by
  ext x; simp
@[simp] theorem conjSchwartz_lineDerivOp (v : E) (f : 𝓢(E, ℂ)) :
    conjSchwartz (∂_{v} f) = ∂_{v} (conjSchwartz f) := by simp [conjSchwartz_def]
@[simp] theorem ofRealSchwartz_lineDerivOp (v : E) (f : 𝓢(E, ℝ)) :
    ofRealSchwartz (∂_{v} f) = ∂_{v} (ofRealSchwartz f) := by simp [ofRealSchwartz_def]
@[simp] theorem reSchwartz_lineDerivOp (v : E) (f : 𝓢(E, ℂ)) :
    reSchwartz (∂_{v} f) = ∂_{v} (reSchwartz f) := by simp [reSchwartz_def]
@[simp] theorem imSchwartz_lineDerivOp (v : E) (f : 𝓢(E, ℂ)) :
    imSchwartz (∂_{v} f) = ∂_{v} (imSchwartz f) := by simp [imSchwartz_def]

end SchwartzAlgebra

section GradAndLaplacian

variable {E 𝕜 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [RCLike 𝕜]

@[simp] theorem conjSchwartz_laplacian (f : 𝓢(E, ℂ)) :
    conjSchwartz (Δ f) = Δ (conjSchwartz f) := by simp [conjSchwartz_def]
@[simp] theorem ofRealSchwartz_laplacian (f : 𝓢(E, ℝ)) :
    ofRealSchwartz (Δ f) = Δ (ofRealSchwartz f) := by simp [ofRealSchwartz_def]
@[simp] theorem reSchwartz_laplacian (f : 𝓢(E, ℂ)) :
    reSchwartz (Δ f) = Δ (reSchwartz f) := by simp [reSchwartz_def]
@[simp] theorem imSchwartz_laplacian (f : 𝓢(E, ℂ)) :
    imSchwartz (Δ f) = Δ (imSchwartz f) := by simp [imSchwartz_def]

/-- Pointwise Euclidean dot product `∇f · ∇g` of gradients of two scalar-valued Schwartz functions,
summed without complex conjugation of either slot. -/
def gradDot (f g : 𝓢(E, 𝕜)) : 𝓢(E, 𝕜) :=
  ∑ i, schwartzMul (∂_{stdOrthonormalBasis ℝ E i} f) (∂_{stdOrthonormalBasis ℝ E i} g)

theorem gradDot_def (f g : 𝓢(E, 𝕜)) :
    gradDot f g =
      ∑ i, schwartzMul (∂_{stdOrthonormalBasis ℝ E i} f) (∂_{stdOrthonormalBasis ℝ E i} g) := by
  rfl

@[simp, grind =]
theorem gradDot_apply (f g : 𝓢(E, 𝕜)) (x : E) :
    gradDot f g x =
      ∑ i, ∂_{stdOrthonormalBasis ℝ E i} f x * ∂_{stdOrthonormalBasis ℝ E i} g x := by
  simp [gradDot]

/-- The gradient dot product `gradDot f g` is independent of the chosen orthonormal basis of `E`. -/
theorem gradDot_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (f g : 𝓢(E, 𝕜)) :
    gradDot f g = ∑ i, schwartzMul (∂_{b i} f) (∂_{b i} g) := by
  classical
  ext x
  simp only [gradDot_apply, sum_apply, schwartzMul_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  set e := stdOrthonormalBasis ℝ E
  set Lf := fderiv ℝ f x
  set Lg := fderiv ℝ g x
  have hexp : ∀ i, Lf (e i) * Lg (e i) =
      ∑ j, ∑ k, ((inner ℝ (b j) (e i) * inner ℝ (b k) (e i) : ℝ) : 𝕜) *
        (Lf (b j) * Lg (b k)) := fun i ↦ by
    conv_lhs => rw [← b.sum_repr' (e i), map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [ContinuousLinearMap.map_smul, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_mul]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner : ∀ k, (∑ i, ((inner ℝ (b j) (e i) * inner ℝ (b k) (e i) : ℝ) : 𝕜) *
      (Lf (b j) * Lg (b k))) = if j = k then Lf (b j) * Lg (b k) else 0 := fun k ↦ by
    rw [← Finset.sum_mul, ← map_sum]
    have hparseval : (∑ i, inner ℝ (b j) (e i) * inner ℝ (b k) (e i)) = inner ℝ (b j) (b k) := by
      simpa [real_inner_comm (e _) (b k)] using e.sum_inner_mul_inner (b j) (b k)
    rw [hparseval, orthonormal_iff_ite.mp b.orthonormal j k]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun k _ ↦ hinner k]
  simp

theorem gradDot_comm (f g : 𝓢(E, 𝕜)) : gradDot f g = gradDot g f := by ext x; simp [mul_comm]
@[simp] theorem gradDot_zero_right (f : 𝓢(E, 𝕜)) : gradDot f 0 = 0 := by ext x; simp
@[simp] theorem gradDot_zero_left (f : 𝓢(E, 𝕜)) : gradDot 0 f = 0 := by ext x; simp
theorem gradDot_add_right (f g h : 𝓢(E, 𝕜)) :
    gradDot f (g + h) = gradDot f g + gradDot f h := by
  ext x; simp [LineDeriv.lineDerivOp_add, mul_add, Finset.sum_add_distrib]
theorem gradDot_add_left (f g h : 𝓢(E, 𝕜)) :
    gradDot (f + g) h = gradDot f h + gradDot g h := by
  ext x; simp [LineDeriv.lineDerivOp_add, add_mul, Finset.sum_add_distrib]
@[simp] theorem gradDot_neg_right (f g : 𝓢(E, 𝕜)) : gradDot f (-g) = -gradDot f g := by
  ext x; simp [LineDeriv.lineDerivOp_neg]
@[simp] theorem gradDot_neg_left (f g : 𝓢(E, 𝕜)) : gradDot (-f) g = -gradDot f g := by
  ext x; simp [LineDeriv.lineDerivOp_neg]
theorem gradDot_sub_right (f g h : 𝓢(E, 𝕜)) :
    gradDot f (g - h) = gradDot f g - gradDot f h := by
  rw [sub_eq_add_neg, gradDot_add_right, gradDot_neg_right, ← sub_eq_add_neg]
theorem gradDot_sub_left (f g h : 𝓢(E, 𝕜)) :
    gradDot (f - g) h = gradDot f h - gradDot g h := by
  rw [sub_eq_add_neg, gradDot_add_left, gradDot_neg_left, ← sub_eq_add_neg]
theorem gradDot_smul_right (c : 𝕜) (f g : 𝓢(E, 𝕜)) :
    gradDot f (c • g) = c • gradDot f g := by
  ext x; simp [LineDeriv.lineDerivOp_smul, mul_left_comm, Finset.mul_sum]
theorem gradDot_smul_left (c : 𝕜) (f g : 𝓢(E, 𝕜)) :
    gradDot (c • f) g = c • gradDot f g := by
  ext x; simp [LineDeriv.lineDerivOp_smul, mul_assoc, Finset.mul_sum]
@[simp] theorem conjSchwartz_gradDot (f g : 𝓢(E, ℂ)) :
    conjSchwartz (gradDot f g) = gradDot (conjSchwartz f) (conjSchwartz g) := by
  ext x; simp [gradDot_apply, ← conjSchwartz_lineDerivOp]
@[simp] theorem ofRealSchwartz_gradDot (f g : 𝓢(E, ℝ)) :
    ofRealSchwartz (gradDot f g) = gradDot (ofRealSchwartz f) (ofRealSchwartz g) := by
  ext x; simp [gradDot_apply, ← ofRealSchwartz_lineDerivOp]

/-- Product rule for the Laplacian on scalar-valued Schwartz functions:
`Δ(f g) = (Δf) g + 2 ∇f · ∇g + f (Δg)`. -/
theorem laplacian_schwartzMul (f g : 𝓢(E, 𝕜)) :
    Δ (schwartzMul f g) =
      schwartzMul (Δ f) g + (2 : 𝕜) • gradDot f g + schwartzMul f (Δ g) := by
  ext x
  simp only [SchwartzMap.laplacian_eq_sum (stdOrthonormalBasis ℝ E), gradDot_def,
    lineDerivOp_schwartzMul, LineDeriv.lineDerivOp_add, add_apply, smul_apply, sum_apply,
    schwartzMul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem gradDot_conjSchwartz_self_apply (f : 𝓢(E, ℂ)) (x : E) :
    gradDot (conjSchwartz f) f x =
      (∑ i, ‖∂_{stdOrthonormalBasis ℝ E i} f x‖ ^ 2 : ℂ) := by
  simp only [gradDot_apply, ← conjSchwartz_lineDerivOp, conjSchwartz_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj']

theorem gradDot_self_conjSchwartz_apply (f : 𝓢(E, ℂ)) (x : E) :
    gradDot f (conjSchwartz f) x =
      (∑ i, ‖∂_{stdOrthonormalBasis ℝ E i} f x‖ ^ 2 : ℂ) := by
  rw [gradDot_comm, gradDot_conjSchwartz_self_apply]

end GradAndLaplacian

section GreensIdentity

variable {E 𝕜 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [RCLike 𝕜]

/-- **Green's identity** on Schwartz space: `∫ ∇f · ∇g = -∫ f Δg`. -/
theorem integral_gradDot_eq_neg_integral_mul_laplacian (f g : 𝓢(E, 𝕜)) :
    ∫ x, gradDot f g x = -∫ x, f x * Δ g x := by
  have hgreen :=
    SchwartzMap.integral_bilinear_laplacian_right_eq_neg_sum (μ := volume)
      (stdOrthonormalBasis ℝ E) f g (ContinuousLinearMap.mul ℝ 𝕜)
  have hsum : ∫ x, gradDot f g x =
      ∑ i, ∫ x, ∂_{stdOrthonormalBasis ℝ E i} f x * ∂_{stdOrthonormalBasis ℝ E i} g x := by
    simp_rw [gradDot_apply]
    exact integral_finsetSum _ fun i _ ↦
      (schwartzMul (∂_{stdOrthonormalBasis ℝ E i} f) (∂_{stdOrthonormalBasis ℝ E i} g)).integrable
  rw [hsum]
  simpa [ContinuousLinearMap.mul_apply'] using neg_eq_iff_eq_neg.mp hgreen.symm

/-- **Green's identity** on Schwartz space in Laplacian-first form: `∫ f Δg = -∫ ∇f · ∇g`. -/
theorem integral_mul_laplacian_eq_neg_integral_gradDot (f g : 𝓢(E, 𝕜)) :
    ∫ x, f x * Δ g x = -∫ x, gradDot f g x := by
  rw [integral_gradDot_eq_neg_integral_mul_laplacian, neg_neg]

/-- The integral of `∇f* · ∇f` equals the integral of the squared Euclidean gradient norm. -/
theorem integral_gradDot_conjSchwartz_self (f : 𝓢(E, ℂ)) :
    ∫ x, gradDot (conjSchwartz f) f x =
      ∫ x, (∑ i, ‖∂_{stdOrthonormalBasis ℝ E i} f x‖ ^ 2 : ℂ) := by
  simp_rw [gradDot_conjSchwartz_self_apply]

/-- Nondegeneracy of pairing a complex Schwartz function against all real Schwartz test functions:
if `∫ f(x) φ(x) dx = 0` for every `φ : 𝓢(E, ℝ)`, then `f = 0`. -/
theorem eq_zero_of_forall_integral_mul_ofReal_eq_zero {f : 𝓢(E, ℂ)}
    (h : ∀ φ : 𝓢(E, ℝ), ∫ x, f x * (φ x : ℂ) = 0) : f = 0 := by
  have hre : reSchwartz f = 0 := by
    have hint : ∫ x, ‖reSchwartz f x‖ ^ 2 = 0 := by
      have h0 := congrArg Complex.re (h (reSchwartz f))
      have hcomm := Complex.reCLM.integral_comp_comm (μ := volume)
        (schwartzMul f (ofRealSchwartz (reSchwartz f))).integrable
      change ∫ x, (f x * (reSchwartz f x : ℂ)).re = (∫ x, f x * (reSchwartz f x : ℂ)).re at hcomm
      have hre_sq : (fun x ↦ ‖reSchwartz f x‖ ^ 2) = fun x ↦ (f x * (reSchwartz f x : ℂ)).re := by
        ext x; simp [Real.norm_eq_abs, sq]
      rw [hre_sq, hcomm, h0, Complex.zero_re]
    exact (SchwartzMap.integral_norm_sq_eq_zero_iff (μ := volume)).mp hint
  have him : imSchwartz f = 0 := by
    have hint : ∫ x, ‖imSchwartz f x‖ ^ 2 = 0 := by
      have h0 := congrArg Complex.im (h (imSchwartz f))
      have hcomm := Complex.imCLM.integral_comp_comm (μ := volume)
        (schwartzMul f (ofRealSchwartz (imSchwartz f))).integrable
      change ∫ x, (f x * (imSchwartz f x : ℂ)).im = (∫ x, f x * (imSchwartz f x : ℂ)).im at hcomm
      have him_sq : (fun x ↦ ‖imSchwartz f x‖ ^ 2) = fun x ↦ (f x * (imSchwartz f x : ℂ)).im := by
        ext x; simp [Real.norm_eq_abs, sq]
      rw [him_sq, hcomm, h0, Complex.zero_im]
    exact (SchwartzMap.integral_norm_sq_eq_zero_iff (μ := volume)).mp hint
  rw [← ofRealSchwartz_reSchwartz_add_I_smul_imSchwartz f, hre, him]; simp

end GreensIdentity

end Papers.arxiv_2504_20576
