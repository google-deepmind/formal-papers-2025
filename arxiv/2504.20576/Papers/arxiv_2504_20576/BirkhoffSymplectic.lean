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

public import Papers.arxiv_2504_20576.MultilinearVarGrad
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Birkhoff Symplectic Equivalence and Klein--Gordon--Wave Hamiltonians

This module formalizes the real-to-Birkhoff canonical field coordinate transformation, proves that
pullback along `birkhoffCLE` intertwines the complex Birkhoff Poisson bracket with the real
canonical Poisson bracket, and defines the Klein--Gordon--Wave (KGW) Hamiltonians `H_0 = h + k`,
`H_1`, and `H_ε = H_0 + ε H_1` in both real and Birkhoff coordinates under standard Lean axioms
(`arXiv:2504.20576v2`, Marangon, Ponno, and Zanelli).

## Main declarations

- `Papers.«arxiv-2504.20576».RealVarGrad`, `Papers.«arxiv-2504.20576».realPoissonBracket`,
  `Papers.«arxiv-2504.20576».birkhoffCLE`, `Papers.«arxiv-2504.20576».fieldPoissonBracket`,
  `Papers.«arxiv-2504.20576».realPoissonBracket_comp_birkhoffCLE`
- `Papers.«arxiv-2504.20576».kgwRealH`, `Papers.«arxiv-2504.20576».kgwRealK`,
  `Papers.«arxiv-2504.20576».kgwRealH0`, `Papers.«arxiv-2504.20576».kgwRealH1`,
  `Papers.«arxiv-2504.20576».kgwRealHam`
- `Papers.«arxiv-2504.20576».kgwH`, `Papers.«arxiv-2504.20576».kgwK`,
  `Papers.«arxiv-2504.20576».kgwH0`, `Papers.«arxiv-2504.20576».kgwH1`,
  `Papers.«arxiv-2504.20576».kgwHam`
- `Papers.«arxiv-2504.20576».kgwHam_birkhoffCLE`,
  `Papers.«arxiv-2504.20576».fieldPoissonBracket_kgwH_kgwK`,
  `Papers.«arxiv-2504.20576».realPoissonBracket_kgwRealH_kgwRealK`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.20576v2`):
- Section 2 (`\label{sec:model}`, `\eqref{eq:Heps}`, `\eqref{eq:H0structure}`,
  `\eqref{eq:HpertuIniziale}`, lines 284--316): real canonical KGW Hamiltonian, Birkhoff
  coordinate transformation `\psi = (u + i p_u) / \sqrt{2}`, transformed Hamiltonian
  `H_\varepsilon`, canonical Poisson brackets, and decoupling `\{h, k\} = 0`.

-/

public section

noncomputable section

namespace Papers.arxiv_2504_20576

open MeasureTheory Filter
open scoped SchwartzMap LineDeriv Laplacian

/-- Four-component Schwartz variational gradient `(δF/δu, δF/δp_u, δF/δϕ, δF/δp_ϕ)` on
`RealFieldPhaseSpace E`. -/
@[ext]
structure RealVarGrad (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Variational derivative `δF / δu`. -/
  dU : 𝓢(E, ℂ)
  /-- Variational derivative `δF / δp_u`. -/
  dPU : 𝓢(E, ℂ)
  /-- Variational derivative `δF / δϕ`. -/
  dPhi : 𝓢(E, ℂ)
  /-- Variational derivative `δF / δp_ϕ`. -/
  dPPhi : 𝓢(E, ℂ)

namespace RealVarGrad

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Zero real-coordinate variational gradient on `E`. -/
instance instZero : Zero (RealVarGrad E) := ⟨⟨0, 0, 0, 0⟩⟩
@[simp] theorem zero_dU : (0 : RealVarGrad E).dU = 0 := by rfl
@[simp] theorem zero_dPU : (0 : RealVarGrad E).dPU = 0 := by rfl
@[simp] theorem zero_dPhi : (0 : RealVarGrad E).dPhi = 0 := by rfl
@[simp] theorem zero_dPPhi : (0 : RealVarGrad E).dPPhi = 0 := by rfl

end RealVarGrad

section BirkhoffEquivalence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section RealCalculus
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Integral pairing of `g : RealVarGrad E` against `δr = (δu, δp_u, δϕ, δp_ϕ)`. -/
def realVarGradPair (g : RealVarGrad E) (δr : RealFieldPhaseSpace E) : ℂ :=
  ∫ x, (g.dU x * (δr.1 x : ℂ) + g.dPU x * (δr.2.1 x : ℂ) +
    g.dPhi x * (δr.2.2.1 x : ℂ) + g.dPPhi x * (δr.2.2.2 x : ℂ))

theorem realVarGradPair_def (g : RealVarGrad E) (δr : RealFieldPhaseSpace E) :
    realVarGradPair g δr =
      ∫ x, (g.dU x * (δr.1 x : ℂ) + g.dPU x * (δr.2.1 x : ℂ) +
        g.dPhi x * (δr.2.2.1 x : ℂ) + g.dPPhi x * (δr.2.2.2 x : ℂ)) := by rfl

/-- Finite-dimensional affine-subspace Fréchet differentiability of `F : RealFieldPhaseSpace E → ℂ`
at `r` with real-coordinate variational gradient `g : RealVarGrad E`. -/
def HasRealVarGradAt (F : RealFieldPhaseSpace E → ℂ) (g : RealVarGrad E)
    (r : RealFieldPhaseSpace E) : Prop :=
  ∀ (n : ℕ) (δr : Fin n → RealFieldPhaseSpace E),
    HasFDerivAt (fun p : Fin n → ℝ ↦ F (r + ∑ i, p i • δr i))
      (∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).smulRight
        (realVarGradPair g (δr i))) 0

theorem hasRealVarGradAt_def (F : RealFieldPhaseSpace E → ℂ) (g : RealVarGrad E)
    (r : RealFieldPhaseSpace E) :
    HasRealVarGradAt F g r ↔
      ∀ (n : ℕ) (δr : Fin n → RealFieldPhaseSpace E),
        HasFDerivAt (fun p : Fin n → ℝ ↦ F (r + ∑ i, p i • δr i))
          (∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).smulRight
            (realVarGradPair g (δr i))) 0 := by rfl

theorem HasRealVarGradAt.hasDerivAt {F : RealFieldPhaseSpace E → ℂ} {g : RealVarGrad E}
    {r : RealFieldPhaseSpace E} (hF : HasRealVarGradAt F g r) (δr : RealFieldPhaseSpace E) :
    HasDerivAt (fun t : ℝ ↦ F (r + t • δr)) (realVarGradPair g δr) 0 := by
  have hpi : HasDerivAt (fun t : ℝ ↦ fun _ : Fin 1 ↦ t) (fun _ ↦ 1) (0 : ℝ) :=
    hasDerivAt_pi.mpr fun _ ↦ hasDerivAt_id (0 : ℝ)
  have hAt : HasFDerivAt (fun p : Fin 1 → ℝ ↦ F (r + ∑ i, p i • ![δr] i))
      (∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) i).smulRight
        (realVarGradPair g (![δr] i))) 0 := hF 1 ![δr]
  refine ((hAt.comp_hasDerivAt (0 : ℝ) hpi).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ by simp)).congr_deriv (by simp)

theorem HasRealVarGradAt.unique {F : RealFieldPhaseSpace E → ℂ} {g₁ g₂ : RealVarGrad E}
    {r : RealFieldPhaseSpace E} (h₁ : HasRealVarGradAt F g₁ r) (h₂ : HasRealVarGradAt F g₂ r) :
    g₁ = g₂ := by
  have hpair : ∀ δr : RealFieldPhaseSpace E, realVarGradPair g₁ δr = realVarGradPair g₂ δr :=
    fun δr ↦ (h₁.hasDerivAt δr).unique (h₂.hasDerivAt δr)
  have hsub : ∀ {a b : 𝓢(E, ℂ)},
      (∀ φ : 𝓢(E, ℝ), ∫ x, a x * (φ x : ℂ) = ∫ x, b x * (φ x : ℂ)) → a = b := by
    intro a b hab
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_integral_mul_ofReal_eq_zero fun φ ↦ ?_
    simp_rw [sub_apply, sub_mul]
    have hint := integral_sub (μ := volume) (schwartzMul a (ofRealSchwartz φ)).integrable
      (schwartzMul b (ofRealSchwartz φ)).integrable
    simp only [schwartzMul_apply, ofRealSchwartz_apply] at hint
    rw [hint, hab φ, sub_self]
  ext1
  · exact hsub fun φ ↦ by simpa [realVarGradPair_def] using hpair (φ, 0, 0, 0)
  · exact hsub fun φ ↦ by simpa [realVarGradPair_def] using hpair (0, φ, 0, 0)
  · exact hsub fun φ ↦ by simpa [realVarGradPair_def] using hpair (0, 0, φ, 0)
  · exact hsub fun φ ↦ by simpa [realVarGradPair_def] using hpair (0, 0, 0, φ)

theorem HasRealVarGradAt.congr {F₁ F₂ : RealFieldPhaseSpace E → ℂ} {g : RealVarGrad E}
    {r : RealFieldPhaseSpace E} (hF : HasRealVarGradAt F₁ g r) (heq : ∀ x, F₁ x = F₂ x) :
    HasRealVarGradAt F₂ g r :=
  fun n δr ↦ by simpa only [heq] using hF n δr

end RealCalculus

/-- Existence of a real-coordinate Schwartz variational gradient everywhere on
`RealFieldPhaseSpace E`. -/
def HasRealVarGrad [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (F : RealFieldPhaseSpace E → ℂ) : Prop :=
  ∀ r, ∃ g, HasRealVarGradAt F g r

theorem hasRealVarGrad_def [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (F : RealFieldPhaseSpace E → ℂ) :
    HasRealVarGrad F ↔ ∀ r, ∃ g, HasRealVarGradAt F g r := by rfl

/-- Totalized real-coordinate variational gradient of `F` at `r`. -/
def realVarGradAt [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (F : RealFieldPhaseSpace E → ℂ) (r : RealFieldPhaseSpace E) : RealVarGrad E := by
  classical
  exact if h : ∃ g, HasRealVarGradAt F g r then h.choose else 0

section RealBracket
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem HasRealVarGradAt.realVarGradAt_eq {F : RealFieldPhaseSpace E → ℂ} {g : RealVarGrad E}
    {r : RealFieldPhaseSpace E} (h : HasRealVarGradAt F g r) : realVarGradAt F r = g := by
  classical
  have hex : ∃ g', HasRealVarGradAt F g' r := ⟨g, h⟩
  have hchoose : realVarGradAt F r = hex.choose := by simp [realVarGradAt, hex]
  exact hchoose.trans (hex.choose_spec.unique h)

/-- Canonical real-coordinate field Poisson bracket `{F, G}` on `RealFieldPhaseSpace E`. -/
def realPoissonBracket (F G : RealFieldPhaseSpace E → ℂ) (r : RealFieldPhaseSpace E) : ℂ :=
  ∫ x, (((realVarGradAt F r).dU x * (realVarGradAt G r).dPU x -
        (realVarGradAt F r).dPU x * (realVarGradAt G r).dU x) +
      ((realVarGradAt F r).dPhi x * (realVarGradAt G r).dPPhi x -
        (realVarGradAt F r).dPPhi x * (realVarGradAt G r).dPhi x))

theorem realPoissonBracket_def (F G : RealFieldPhaseSpace E → ℂ) (r : RealFieldPhaseSpace E) :
    realPoissonBracket F G r =
      ∫ x, (((realVarGradAt F r).dU x * (realVarGradAt G r).dPU x -
            (realVarGradAt F r).dPU x * (realVarGradAt G r).dU x) +
          ((realVarGradAt F r).dPhi x * (realVarGradAt G r).dPPhi x -
            (realVarGradAt F r).dPPhi x * (realVarGradAt G r).dPhi x)) := by rfl

end RealBracket

/-- Canonical Birkhoff continuous ℝ-linear coordinate equivalence
`(u, p_u, ϕ, p_ϕ) ↦ (ψ, ϕ, p_ϕ)` with `ψ = (u + i p_u) / √2`. -/
def birkhoffCLE {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    RealFieldPhaseSpace V ≃L[ℝ] BirkhoffPhaseSpace V where
  toFun r :=
    (((1 / Real.sqrt 2 : ℝ) : ℂ) • (ofRealSchwartz r.1 + Complex.I • ofRealSchwartz r.2.1),
      r.2.2.1, r.2.2.2)
  map_add' r₁ r₂ := Prod.ext (by ext x; simp; ring) rfl
  map_smul' c r := Prod.ext (by ext x; simp [Complex.real_smul]; ring) rfl
  invFun w := (Real.sqrt 2 • reSchwartz w.1, Real.sqrt 2 • imSchwartz w.1, w.2.1, w.2.2)
  left_inv r := by
    have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · ext x
      simp only [smul_apply, add_apply, reSchwartz_apply,
        ofRealSchwartz_apply, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
      field_simp [h2]
    · ext x
      simp only [smul_apply, add_apply, imSchwartz_apply,
        ofRealSchwartz_apply, smul_eq_mul, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, one_mul, zero_mul, add_zero,
        zero_add]
      field_simp [h2]
  right_inv w := by
    have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
    refine Prod.ext ?_ rfl; ext x
    simp only [smul_apply, add_apply, ofRealSchwartz_apply,
      reSchwartz_apply, imSchwartz_apply, smul_eq_mul, one_div]
    have hreim : ((w.1 x).re : ℂ) + Complex.I * ((w.1 x).im : ℂ) = w.1 x := by
      simp [mul_comm Complex.I]
    have hpush : (↑(Real.sqrt 2 * (w.1 x).re) + Complex.I * ↑(Real.sqrt 2 * (w.1 x).im)) =
        (Real.sqrt 2 : ℂ) * (((w.1 x).re : ℂ) + Complex.I * ((w.1 x).im : ℂ)) := by
      push_cast; ring
    have hinv : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (Real.sqrt 2 : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ h2, Complex.ofReal_one]
    rw [hpush, ← mul_assoc, hinv, one_mul, hreim]
  continuous_toFun := by
    have h1 : Continuous (fun r : RealFieldPhaseSpace V ↦ ofRealSchwartz r.1) :=
      continuous_ofRealSchwartz.comp continuous_fst
    have h2 : Continuous (fun r : RealFieldPhaseSpace V ↦ ofRealSchwartz r.2.1) :=
      continuous_ofRealSchwartz.comp (continuous_fst.comp continuous_snd)
    exact ((h1.add (h2.const_smul Complex.I)).const_smul ((1 / Real.sqrt 2 : ℝ) : ℂ)).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  continuous_invFun := by
    have hre : Continuous (fun w : BirkhoffPhaseSpace V ↦ reSchwartz w.1) :=
      continuous_reSchwartz.comp continuous_fst
    have him : Continuous (fun w : BirkhoffPhaseSpace V ↦ imSchwartz w.1) :=
      continuous_imSchwartz.comp continuous_fst
    exact (hre.const_smul (Real.sqrt 2)).prodMk ((him.const_smul (Real.sqrt 2)).prodMk
      ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd)))

@[simp] theorem birkhoffCLE_fst {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (r : RealFieldPhaseSpace V) :
    (birkhoffCLE r).1 =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • (ofRealSchwartz r.1 + Complex.I • ofRealSchwartz r.2.1) := by
  rfl
@[simp] theorem birkhoffCLE_snd_fst {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (r : RealFieldPhaseSpace V) : (birkhoffCLE r).2.1 = r.2.2.1 := by rfl
@[simp] theorem birkhoffCLE_snd_snd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (r : RealFieldPhaseSpace V) : (birkhoffCLE r).2.2 = r.2.2.2 := by rfl
@[simp] theorem birkhoffCLE_symm_fst {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (w : BirkhoffPhaseSpace V) : (birkhoffCLE.symm w).1 = Real.sqrt 2 • reSchwartz w.1 := by rfl
@[simp] theorem birkhoffCLE_symm_snd_fst {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (w : BirkhoffPhaseSpace V) :
    (birkhoffCLE.symm w).2.1 = Real.sqrt 2 • imSchwartz w.1 := by rfl
@[simp] theorem birkhoffCLE_symm_snd_snd_fst {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (w : BirkhoffPhaseSpace V) : (birkhoffCLE.symm w).2.2.1 = w.2.1 := by rfl
@[simp] theorem birkhoffCLE_symm_snd_snd_snd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (w : BirkhoffPhaseSpace V) : (birkhoffCLE.symm w).2.2.2 = w.2.2 := by rfl

section PoissonEquivalence
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Pullback of a Birkhoff variational gradient along `birkhoffCLE`. -/
theorem HasVarGradAt.comp_birkhoffCLE {F : BirkhoffPhaseSpace E → ℂ} {g : VarGrad E}
    {r : RealFieldPhaseSpace E} (hF : HasVarGradAt F g (birkhoffCLE r)) :
    HasRealVarGradAt (F ∘ birkhoffCLE)
      ⟨((1 / Real.sqrt 2 : ℝ) : ℂ) • (g.dPsi + g.dPsiConj),
       (Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) • (g.dPsi - g.dPsiConj),
       g.dPhi, g.dPPhi⟩ r := by
  rw [hasVarGradAt_def] at hF
  intro n δr
  have hcomp := hF n (fun i ↦ birkhoffCLE (δr i))
  have hlin : ∀ p : Fin n → ℝ,
      birkhoffCLE (r + ∑ i, p i • δr i) = birkhoffCLE r + ∑ i, p i • birkhoffCLE (δr i) := by
    intro p; simp [map_add, map_sum]
  refine (hcomp.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p ↦ by simp [hlin p])).congr_fderiv ?_
  ext p
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
  simp only [varGradPair_def, realVarGradPair_def, birkhoffCLE_fst, birkhoffCLE_snd_fst,
    birkhoffCLE_snd_snd]
  congr 1; ext x
  simp only [smul_apply, add_apply, sub_apply,
    ofRealSchwartz_apply, smul_eq_mul, star_add, star_mul', Complex.star_def, Complex.conj_I,
    Complex.conj_ofReal]
  ring

/-- Complex Birkhoff field Poisson bracket `{F, G}` (`{ψ(x), ψ*(y)} = -i δ(x - y)`). -/
def fieldPoissonBracket (F G : BirkhoffPhaseSpace E → ℂ) (w : BirkhoffPhaseSpace E) : ℂ :=
  ∫ x, (-Complex.I * ((varGradAt F w).dPsi x * (varGradAt G w).dPsiConj x -
        (varGradAt F w).dPsiConj x * (varGradAt G w).dPsi x) +
      ((varGradAt F w).dPhi x * (varGradAt G w).dPPhi x -
        (varGradAt F w).dPPhi x * (varGradAt G w).dPhi x))

theorem fieldPoissonBracket_def (F G : BirkhoffPhaseSpace E → ℂ) (w : BirkhoffPhaseSpace E) :
    fieldPoissonBracket F G w =
      ∫ x, (-Complex.I * ((varGradAt F w).dPsi x * (varGradAt G w).dPsiConj x -
            (varGradAt F w).dPsiConj x * (varGradAt G w).dPsi x) +
          ((varGradAt F w).dPhi x * (varGradAt G w).dPPhi x -
            (varGradAt F w).dPPhi x * (varGradAt G w).dPhi x)) := by rfl

private def bracketDensity (g₁ g₂ : VarGrad E) : 𝓢(E, ℂ) :=
  (-Complex.I) • (schwartzMul g₁.dPsi g₂.dPsiConj - schwartzMul g₁.dPsiConj g₂.dPsi) +
    (schwartzMul g₁.dPhi g₂.dPPhi - schwartzMul g₁.dPPhi g₂.dPhi)

private theorem fieldPoissonBracket_eq_integral_density (F G : BirkhoffPhaseSpace E → ℂ)
    (w : BirkhoffPhaseSpace E) :
    fieldPoissonBracket F G w = ∫ x, bracketDensity (varGradAt F w) (varGradAt G w) x := by
  simp [fieldPoissonBracket_def, bracketDensity]

/-- Antisymmetry of the Birkhoff field Poisson bracket: `{F, G} = -{G, F}`. -/
theorem fieldPoissonBracket_antisymm (F G : BirkhoffPhaseSpace E → ℂ)
    (w : BirkhoffPhaseSpace E) :
    fieldPoissonBracket F G w = -fieldPoissonBracket G F w := by
  simp only [fieldPoissonBracket_def, ← integral_neg]
  congr 1; ext x; ring

@[simp] theorem fieldPoissonBracket_self (F : BirkhoffPhaseSpace E → ℂ)
    (w : BirkhoffPhaseSpace E) : fieldPoissonBracket F F w = 0 := by
  simp only [fieldPoissonBracket_def]
  have h0 : (fun x ↦ -Complex.I * ((varGradAt F w).dPsi x * (varGradAt F w).dPsiConj x -
        (varGradAt F w).dPsiConj x * (varGradAt F w).dPsi x) +
      ((varGradAt F w).dPhi x * (varGradAt F w).dPPhi x -
        (varGradAt F w).dPPhi x * (varGradAt F w).dPhi x)) = fun _ ↦ 0 := by ext x; ring
  rw [h0]; simp

@[simp] theorem fieldPoissonBracket_const_left (c : ℂ) (G : BirkhoffPhaseSpace E → ℂ)
    (w : BirkhoffPhaseSpace E) : fieldPoissonBracket (fun _ ↦ c) G w = 0 := by
  simp [fieldPoissonBracket_def]

@[simp] theorem fieldPoissonBracket_const_right (F : BirkhoffPhaseSpace E → ℂ) (c : ℂ)
    (w : BirkhoffPhaseSpace E) : fieldPoissonBracket F (fun _ ↦ c) w = 0 := by
  simp [fieldPoissonBracket_def]

theorem fieldPoissonBracket_add_left {F₁ F₂ : BirkhoffPhaseSpace E → ℂ}
    (G : BirkhoffPhaseSpace E → ℂ) (h₁ : HasVarGrad F₁) (h₂ : HasVarGrad F₂)
    (w : BirkhoffPhaseSpace E) :
    fieldPoissonBracket (F₁ + F₂) G w =
      fieldPoissonBracket F₁ G w + fieldPoissonBracket F₂ G w := by
  simp only [fieldPoissonBracket_eq_integral_density, varGradAt_add h₁ h₂]
  rw [← integral_add (bracketDensity (varGradAt F₁ w) (varGradAt G w)).integrable
    (bracketDensity (varGradAt F₂ w) (varGradAt G w)).integrable]
  congr 1; ext x; simp [bracketDensity]; ring

theorem fieldPoissonBracket_add_right (F : BirkhoffPhaseSpace E → ℂ)
    {G₁ G₂ : BirkhoffPhaseSpace E → ℂ} (h₁ : HasVarGrad G₁) (h₂ : HasVarGrad G₂)
    (w : BirkhoffPhaseSpace E) :
    fieldPoissonBracket F (G₁ + G₂) w =
      fieldPoissonBracket F G₁ w + fieldPoissonBracket F G₂ w := by
  rw [fieldPoissonBracket_antisymm F (G₁ + G₂), fieldPoissonBracket_add_left F h₁ h₂, neg_add,
    ← fieldPoissonBracket_antisymm F G₁, ← fieldPoissonBracket_antisymm F G₂]

theorem fieldPoissonBracket_smul_left (c : ℂ) {F : BirkhoffPhaseSpace E → ℂ}
    (G : BirkhoffPhaseSpace E → ℂ) (hF : HasVarGrad F) (w : BirkhoffPhaseSpace E) :
    fieldPoissonBracket (c • F) G w = c * fieldPoissonBracket F G w := by
  simp only [fieldPoissonBracket_eq_integral_density, varGradAt_smul c hF, ← integral_const_mul]
  congr 1; ext x; simp [bracketDensity]; ring

theorem fieldPoissonBracket_smul_right (F : BirkhoffPhaseSpace E → ℂ) (c : ℂ)
    {G : BirkhoffPhaseSpace E → ℂ} (hG : HasVarGrad G) (w : BirkhoffPhaseSpace E) :
    fieldPoissonBracket F (c • G) w = c * fieldPoissonBracket F G w := by
  rw [fieldPoissonBracket_antisymm F (c • G), fieldPoissonBracket_smul_left c F hG, ← mul_neg,
    ← fieldPoissonBracket_antisymm F G]

theorem fieldPoissonBracket_sub_left {F₁ F₂ : BirkhoffPhaseSpace E → ℂ}
    (G : BirkhoffPhaseSpace E → ℂ) (h₁ : HasVarGrad F₁) (h₂ : HasVarGrad F₂)
    (w : BirkhoffPhaseSpace E) :
    fieldPoissonBracket (F₁ - F₂) G w =
      fieldPoissonBracket F₁ G w - fieldPoissonBracket F₂ G w := by
  have hneg : -F₂ = (-1 : ℂ) • F₂ := by ext u; simp
  rw [sub_eq_add_neg, fieldPoissonBracket_add_left G h₁ h₂.neg, hneg,
    fieldPoissonBracket_smul_left (-1) G h₂]; ring

theorem fieldPoissonBracket_sub_right (F : BirkhoffPhaseSpace E → ℂ)
    {G₁ G₂ : BirkhoffPhaseSpace E → ℂ} (h₁ : HasVarGrad G₁) (h₂ : HasVarGrad G₂)
    (w : BirkhoffPhaseSpace E) :
    fieldPoissonBracket F (G₁ - G₂) w =
      fieldPoissonBracket F G₁ w - fieldPoissonBracket F G₂ w := by
  rw [fieldPoissonBracket_antisymm F (G₁ - G₂), fieldPoissonBracket_sub_left F h₁ h₂,
    fieldPoissonBracket_antisymm G₁ F, fieldPoissonBracket_antisymm G₂ F]
  ring

/-- **Symplectic Poisson bracket theorem**: pulling back functionals along `birkhoffCLE` intertwines
the complex Birkhoff Poisson bracket `fieldPoissonBracket` with the canonical real-coordinate
Poisson bracket `realPoissonBracket`. -/
theorem realPoissonBracket_comp_birkhoffCLE {F G : BirkhoffPhaseSpace E → ℂ}
    (hF : HasVarGrad F) (hG : HasVarGrad G) (r : RealFieldPhaseSpace E) :
    realPoissonBracket (F ∘ birkhoffCLE) (G ∘ birkhoffCLE) r =
      fieldPoissonBracket F G (birkhoffCLE r) := by
  have hrF := ((hF.hasVarGradAt (birkhoffCLE r)).comp_birkhoffCLE).realVarGradAt_eq
  have hrG := ((hG.hasVarGradAt (birkhoffCLE r)).comp_birkhoffCLE).realVarGradAt_eq
  rw [realPoissonBracket_def, fieldPoissonBracket_def, hrF, hrG]
  congr 1; ext x
  simp only [smul_apply, add_apply, sub_apply, smul_eq_mul]
  set c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have hc2 : c ^ 2 = (1 / 2 : ℂ) := by
    have hsq : ((1 / Real.sqrt 2 : ℝ)) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
    calc
      c ^ 2 = (((1 / Real.sqrt 2 : ℝ) ^ 2 : ℝ) : ℂ) := by rw [← Complex.ofReal_pow]
      _ = ((1 / 2 : ℝ) : ℂ) := by rw [hsq]
      _ = (1 / 2 : ℂ) := by push_cast; rfl
  set a₁ := (varGradAt F (birkhoffCLE r)).dPsi x
  set a₂ := (varGradAt F (birkhoffCLE r)).dPsiConj x
  set b₁ := (varGradAt G (birkhoffCLE r)).dPsi x
  set b₂ := (varGradAt G (birkhoffCLE r)).dPsiConj x
  calc
    (c * (a₁ + a₂) * (Complex.I * c * (b₁ - b₂)) - Complex.I * c * (a₁ - a₂) * (c * (b₁ + b₂))) +
      ((varGradAt F (birkhoffCLE r)).dPhi x * (varGradAt G (birkhoffCLE r)).dPPhi x -
        (varGradAt F (birkhoffCLE r)).dPPhi x * (varGradAt G (birkhoffCLE r)).dPhi x)
      = (-2 * Complex.I * c ^ 2) * (a₁ * b₂ - a₂ * b₁) +
          ((varGradAt F (birkhoffCLE r)).dPhi x * (varGradAt G (birkhoffCLE r)).dPPhi x -
            (varGradAt F (birkhoffCLE r)).dPPhi x * (varGradAt G (birkhoffCLE r)).dPhi x) := by
        ring
    _ = -Complex.I * (a₁ * b₂ - a₂ * b₁) +
          ((varGradAt F (birkhoffCLE r)).dPhi x * (varGradAt G (birkhoffCLE r)).dPPhi x -
            (varGradAt F (birkhoffCLE r)).dPPhi x * (varGradAt G (birkhoffCLE r)).dPhi x) := by
        rw [hc2]; ring

end PoissonEquivalence

/-! ### Klein--Gordon--Wave Hamiltonians in Real and Birkhoff Coordinates -/

section KGWHamiltonians

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Real harmonic-oscillator unperturbed Hamiltonian `h(u, p_u) = ∫ (p_u² + u²) / 2` in real
coordinates. -/
def kgwRealH (r : RealFieldPhaseSpace E) : ℂ :=
  ∫ x, (((r.2.1 x ^ 2 + r.1 x ^ 2) / 2 : ℝ) : ℂ)

/-- Free-particle unperturbed Hamiltonian `k(p_ϕ) = ∫ p_ϕ² / 2` in real coordinates. -/
def kgwRealK (r : RealFieldPhaseSpace E) : ℂ :=
  ∫ x, ((r.2.2.2 x ^ 2 / 2 : ℝ) : ℂ)

/-- Unperturbed KGW Hamiltonian `H_0 = h + k` in real coordinates. -/
def kgwRealH0 (r : RealFieldPhaseSpace E) : ℂ := kgwRealH r + kgwRealK r

/-- Yukawa-coupled gradient perturbation `H_1(u, ϕ) = ∫ ((|∇u|² + |∇ϕ|²) / 2 + ϕ u²)` in real
coordinates. -/
def kgwRealH1 (r : RealFieldPhaseSpace E) : ℂ :=
  ∫ x, (((gradDot r.1 r.1 x + gradDot r.2.2.1 r.2.2.1 x) / 2 + r.2.2.1 x * r.1 x ^ 2 : ℝ) : ℂ)

/-- Full rescaled KGW Hamiltonian `H_ε = H_0 + ε H_1` in real coordinates. -/
def kgwRealHam (ε : ℝ) (r : RealFieldPhaseSpace E) : ℂ := kgwRealH0 r + (ε : ℂ) * kgwRealH1 r

/-- Harmonic-oscillator unperturbed Hamiltonian `h(ψ) = ∫ |ψ|² = ∫ ψ ψ*` in Birkhoff coordinates. -/
def kgwH (w : BirkhoffPhaseSpace E) : ℂ := ∫ x, w.1 x * star (w.1 x)

/-- Free-particle unperturbed Hamiltonian `k(p_ϕ) = (1/2) ∫ p_ϕ²` in Birkhoff coordinates. -/
def kgwK (w : BirkhoffPhaseSpace E) : ℂ := (1 / 2 : ℂ) * ∫ x, (w.2.2 x : ℂ) * (w.2.2 x : ℂ)

/-- Unperturbed KGW Hamiltonian `H_0 = h + k` in Birkhoff coordinates. -/
def kgwH0 (w : BirkhoffPhaseSpace E) : ℂ := kgwH w + kgwK w

/-- Perturbation Hamiltonian `H_1 = ∫ (|∇ψ + ∇ψ*|² / 4 + |∇ϕ|² / 2 + ϕ (ψ + ψ*)² / 2)` in Birkhoff
coordinates. -/
def kgwH1 (w : BirkhoffPhaseSpace E) : ℂ :=
  (1 / 4 : ℂ) * (∫ x, gradDot (w.1 + conjSchwartz w.1) (w.1 + conjSchwartz w.1) x) +
    (1 / 2 : ℂ) * (∫ x, gradDot (ofRealSchwartz w.2.1) (ofRealSchwartz w.2.1) x) +
    (1 / 2 : ℂ) * ∫ x, (w.2.1 x : ℂ) * (w.1 x + star (w.1 x)) * (w.1 x + star (w.1 x))

/-- Full rescaled KGW Hamiltonian `H_ε = H_0 + ε H_1` in Birkhoff coordinates. -/
def kgwHam (ε : ℝ) (w : BirkhoffPhaseSpace E) : ℂ := kgwH0 w + (ε : ℂ) * kgwH1 w

theorem kgwRealH_def (r : RealFieldPhaseSpace E) :
    kgwRealH r = ∫ x, (((r.2.1 x ^ 2 + r.1 x ^ 2) / 2 : ℝ) : ℂ) := by rfl
theorem kgwRealK_def (r : RealFieldPhaseSpace E) :
    kgwRealK r = ∫ x, ((r.2.2.2 x ^ 2 / 2 : ℝ) : ℂ) := by rfl
theorem kgwRealH0_def (r : RealFieldPhaseSpace E) :
    kgwRealH0 r = kgwRealH r + kgwRealK r := by rfl
theorem kgwRealH1_def (r : RealFieldPhaseSpace E) :
    kgwRealH1 r =
      ∫ x, (((gradDot r.1 r.1 x + gradDot r.2.2.1 r.2.2.1 x) / 2 +
        r.2.2.1 x * r.1 x ^ 2 : ℝ) : ℂ) := by rfl
theorem kgwRealHam_def (ε : ℝ) (r : RealFieldPhaseSpace E) :
    kgwRealHam ε r = kgwRealH0 r + (ε : ℂ) * kgwRealH1 r := by rfl
theorem kgwH_def (w : BirkhoffPhaseSpace E) : kgwH w = ∫ x, w.1 x * star (w.1 x) := by rfl
theorem kgwK_def (w : BirkhoffPhaseSpace E) :
    kgwK w = (1 / 2 : ℂ) * ∫ x, (w.2.2 x : ℂ) * (w.2.2 x : ℂ) := by rfl
theorem kgwH0_def (w : BirkhoffPhaseSpace E) : kgwH0 w = kgwH w + kgwK w := by rfl
theorem kgwH1_def (w : BirkhoffPhaseSpace E) :
    kgwH1 w =
      (1 / 4 : ℂ) * (∫ x, gradDot (w.1 + conjSchwartz w.1) (w.1 + conjSchwartz w.1) x) +
        (1 / 2 : ℂ) * (∫ x, gradDot (ofRealSchwartz w.2.1) (ofRealSchwartz w.2.1) x) +
        (1 / 2 : ℂ) * ∫ x, (w.2.1 x : ℂ) * (w.1 x + star (w.1 x)) * (w.1 x + star (w.1 x)) := by
  rfl
theorem kgwHam_def (ε : ℝ) (w : BirkhoffPhaseSpace E) :
    kgwHam ε w = kgwH0 w + (ε : ℂ) * kgwH1 w := by rfl

/-- `kgwH` equals the complexified `L²` norm squared `∫ ‖ψ(x)‖² dx`. -/
theorem kgwH_eq_integral_norm_sq (w : BirkhoffPhaseSpace E) :
    kgwH w = ∫ x, ((‖w.1 x‖ ^ 2 : ℝ) : ℂ) := by
  rw [kgwH_def]; congr 1; ext x; rw [Complex.star_def, Complex.mul_conj']; norm_cast

/-- Exact pullback identity `h(birkhoffCLE r) = h_real(r)`. -/
theorem kgwH_birkhoffCLE (r : RealFieldPhaseSpace E) :
    kgwH (birkhoffCLE r) = kgwRealH r := by
  rw [kgwH_def, kgwRealH]
  congr 1; ext x
  have hsq : ((1 / Real.sqrt 2 : ℝ)) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
  simp only [birkhoffCLE_fst, smul_apply, add_apply, ofRealSchwartz_apply,
    smul_eq_mul, star_mul', star_add, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  set c : ℝ := 1 / Real.sqrt 2
  have hc : (c : ℂ) * (c : ℂ) = (1 / 2 : ℂ) := by
    calc (c : ℂ) * (c : ℂ) = ((c ^ 2 : ℝ) : ℂ) := by push_cast; ring
    _ = (1 / 2 : ℂ) := by rw [hsq]; push_cast; rfl
  have hprod : (c : ℂ) * ((r.1 x : ℂ) + Complex.I * (r.2.1 x : ℂ)) *
      ((c : ℂ) * ((r.1 x : ℂ) + -Complex.I * (r.2.1 x : ℂ))) =
      ((c : ℂ) * (c : ℂ)) * ((r.1 x : ℂ) ^ 2 - Complex.I ^ 2 * (r.2.1 x : ℂ) ^ 2) := by ring
  rw [hprod, Complex.I_sq, hc]; push_cast; ring

/-- Exact pullback identity `k(birkhoffCLE r) = k_real(r)`. -/
theorem kgwK_birkhoffCLE (r : RealFieldPhaseSpace E) :
    kgwK (birkhoffCLE r) = kgwRealK r := by
  rw [kgwK_def, kgwRealK, ← integral_const_mul]
  congr 1; ext x; simp [birkhoffCLE_snd_snd]; ring

/-- Exact pullback identity `H_0(birkhoffCLE r) = H_{0,real}(r)`. -/
theorem kgwH0_birkhoffCLE (r : RealFieldPhaseSpace E) :
    kgwH0 (birkhoffCLE r) = kgwRealH0 r := by
  rw [kgwH0_def, kgwRealH0, kgwH_birkhoffCLE, kgwK_birkhoffCLE]

/-- Exact pullback identity `H_1(birkhoffCLE r) = H_{1,real}(r)`. -/
theorem kgwH1_birkhoffCLE (r : RealFieldPhaseSpace E) :
    kgwH1 (birkhoffCLE r) = kgwRealH1 r := by
  have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hr2 : (2 : ℝ) * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
    field_simp [h2]; exact (Real.sq_sqrt zero_le_two).symm
  have htwo : (2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (Real.sqrt 2 : ℂ) := by exact_mod_cast hr2
  have hsum : (birkhoffCLE r).1 + conjSchwartz (birkhoffCLE r).1 =
      (Real.sqrt 2 : ℂ) • ofRealSchwartz r.1 := by
    ext x
    simp only [birkhoffCLE_fst, add_apply, smul_apply, conjSchwartz_apply,
      ofRealSchwartz_apply, smul_eq_mul, star_mul', star_add, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I, one_div]
    calc
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((r.1 x : ℂ) + Complex.I * (r.2.1 x : ℂ)) +
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((r.1 x : ℂ) + -Complex.I * (r.2.1 x : ℂ))
        = ((2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * (r.1 x : ℂ) := by ring
      _ = (Real.sqrt 2 : ℂ) * (r.1 x : ℂ) := by rw [htwo]
  have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt zero_le_two
  rw [kgwH1, kgwRealH1, hsum, birkhoffCLE_snd_fst]
  rw [gradDot_smul_left, gradDot_smul_right, ← ofRealSchwartz_gradDot, ← ofRealSchwartz_gradDot]
  set g₁ := ofRealSchwartz (gradDot r.1 r.1)
  set g₂ := ofRealSchwartz (gradDot r.2.2.1 r.2.2.1)
  set g₃ := schwartzMul (ofRealSchwartz r.2.2.1)
    (schwartzMul (ofRealSchwartz r.1) (ofRealSchwartz r.1))
  have ht1 : (1 / 4 : ℂ) * (∫ x, ((Real.sqrt 2 : ℂ) • (Real.sqrt 2 : ℂ) • g₁) x) =
      ∫ x, (1 / 2 : ℂ) * g₁ x := by
    rw [← integral_const_mul]
    congr 1; ext x
    simp only [smul_apply, smul_eq_mul]
    calc (1 / 4 : ℂ) * ((Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) * g₁ x))
        = (1 / 4 : ℂ) * (((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) * g₁ x) := by ring
      _ = (1 / 2 : ℂ) * g₁ x := by rw [hsq2]; ring
  have ht2 : (1 / 2 : ℂ) * (∫ x, g₂ x) = ∫ x, (1 / 2 : ℂ) * g₂ x :=
    (integral_const_mul _ _).symm
  have ht3 : (1 / 2 : ℂ) * (∫ x, (r.2.2.1 x : ℂ) *
      ((birkhoffCLE r).1 x + star ((birkhoffCLE r).1 x)) *
      ((birkhoffCLE r).1 x + star ((birkhoffCLE r).1 x))) = ∫ x, g₃ x := by
    rw [← integral_const_mul]
    congr 1; ext x
    have hx := congrArg (· x) hsum
    simp only [add_apply, conjSchwartz_apply, smul_apply, ofRealSchwartz_apply, smul_eq_mul] at hx
    rw [hx]
    simp only [g₃, schwartzMul_apply, ofRealSchwartz_apply]
    calc (1 / 2 : ℂ) * ((r.2.2.1 x : ℂ) * ((Real.sqrt 2 : ℂ) * (r.1 x : ℂ)) *
          ((Real.sqrt 2 : ℂ) * (r.1 x : ℂ)))
        = (1 / 2 : ℂ) * ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) *
            ((r.2.2.1 x : ℂ) * ((r.1 x : ℂ) * (r.1 x : ℂ))) := by ring
      _ = (r.2.2.1 x : ℂ) * ((r.1 x : ℂ) * (r.1 x : ℂ)) := by rw [hsq2]; ring
  rw [ht1, ht2, ht3]
  have ha12 :=
    integral_add (μ := volume) ((1 / 2 : ℂ) • g₁).integrable ((1 / 2 : ℂ) • g₂).integrable
  have ha123 := integral_add (μ := volume) ((1 / 2 : ℂ) • g₁ + (1 / 2 : ℂ) • g₂).integrable
    g₃.integrable
  simp only [add_apply, smul_apply, smul_eq_mul] at ha12 ha123
  rw [← ha12, ← ha123]
  congr 1; ext x
  simp only [g₁, g₂, g₃, schwartzMul_apply, ofRealSchwartz_apply]
  push_cast; ring

/-- Exact pullback identity `H_ε(birkhoffCLE r) = H_{ε,real}(r)`. -/
theorem kgwHam_birkhoffCLE (ε : ℝ) (r : RealFieldPhaseSpace E) :
    kgwHam ε (birkhoffCLE r) = kgwRealHam ε r := by
  rw [kgwHam_def, kgwRealHam, kgwH0_birkhoffCLE, kgwH1_birkhoffCLE]

theorem hasVarGradAt_kgwH (w : BirkhoffPhaseSpace E) :
    HasVarGradAt kgwH ⟨conjSchwartz w.1, w.1, 0, 0⟩ w :=
  ((hasVarGradAt_integral_mul₂ hasBirkhoffAdjoint_birkhoffPsiLM
    hasBirkhoffAdjoint_birkhoffPsiConjLM w).congr fun u ↦ by simp [kgwH_def]).congr_grad
    (by ext <;> simp)

theorem hasVarGrad_kgwH : HasVarGrad (kgwH (E := E)) :=
  HasVarGrad.of_forall hasVarGradAt_kgwH

@[simp] theorem varGradAt_kgwH (w : BirkhoffPhaseSpace E) :
    varGradAt kgwH w = ⟨conjSchwartz w.1, w.1, 0, 0⟩ :=
  (hasVarGradAt_kgwH w).varGradAt_eq

theorem hasVarGradAt_kgwK (w : BirkhoffPhaseSpace E) :
    HasVarGradAt kgwK ⟨0, 0, 0, ofRealSchwartz w.2.2⟩ w :=
  (((hasVarGradAt_integral_mul₂ hasBirkhoffAdjoint_birkhoffPPhiLM
    hasBirkhoffAdjoint_birkhoffPPhiLM w).const_mul (1 / 2 : ℂ)).congr fun u ↦ by
    simp [kgwK_def]).congr_grad (by
    ext1
    · simp
    · simp
    · simp
    · ext x; simp; ring)

theorem hasVarGrad_kgwK : HasVarGrad (kgwK (E := E)) :=
  HasVarGrad.of_forall hasVarGradAt_kgwK

@[simp] theorem varGradAt_kgwK (w : BirkhoffPhaseSpace E) :
    varGradAt kgwK w = ⟨0, 0, 0, ofRealSchwartz w.2.2⟩ :=
  (hasVarGradAt_kgwK w).varGradAt_eq

theorem hasVarGradAt_kgwH0 (w : BirkhoffPhaseSpace E) :
    HasVarGradAt kgwH0 ⟨conjSchwartz w.1, w.1, 0, ofRealSchwartz w.2.2⟩ w :=
  (((hasVarGradAt_kgwH w).add (hasVarGradAt_kgwK w)).congr fun u ↦ by
    simp [kgwH0_def]).congr_grad (by ext <;> simp)

theorem hasVarGrad_kgwH0 : HasVarGrad (kgwH0 (E := E)) :=
  HasVarGrad.of_forall hasVarGradAt_kgwH0

@[simp] theorem varGradAt_kgwH0 (w : BirkhoffPhaseSpace E) :
    varGradAt kgwH0 w = ⟨conjSchwartz w.1, w.1, 0, ofRealSchwartz w.2.2⟩ :=
  (hasVarGradAt_kgwH0 w).varGradAt_eq

theorem hasVarGradAt_kgwH1 (w : BirkhoffPhaseSpace E) :
    HasVarGradAt kgwH1
      ⟨-(1 / 2 : ℂ) • Δ (w.1 + conjSchwartz w.1) +
          schwartzMul (ofRealSchwartz w.2.1) (w.1 + conjSchwartz w.1),
       -(1 / 2 : ℂ) • Δ (w.1 + conjSchwartz w.1) +
          schwartzMul (ofRealSchwartz w.2.1) (w.1 + conjSchwartz w.1),
       -Δ (ofRealSchwartz w.2.1) +
          (1 / 2 : ℂ) • schwartzMul (w.1 + conjSchwartz w.1) (w.1 + conjSchwartz w.1),
       0⟩ w := by
  have hsumAdj :=
    hasBirkhoffAdjoint_birkhoffPsiLM.add (E := E) hasBirkhoffAdjoint_birkhoffPsiConjLM
  have h1 := (hasVarGradAt_integral_gradDot hsumAdj hsumAdj w).const_mul (1 / 4 : ℂ)
  have h2 := (hasVarGradAt_integral_gradDot hasBirkhoffAdjoint_birkhoffPhiLM
    hasBirkhoffAdjoint_birkhoffPhiLM w).const_mul (1 / 2 : ℂ)
  have h3 :=
    (hasVarGradAt_integral_mul₃ hasBirkhoffAdjoint_birkhoffPhiLM hsumAdj hsumAdj w).const_mul
      (1 / 2 : ℂ)
  refine (((h1.add h2).add h3).congr fun u ↦ ?_).congr_grad ?_
  · rw [kgwH1]
    simp [LinearMap.add_apply, birkhoffPsiLM_apply, birkhoffPsiConjLM_apply, birkhoffPhiLM_apply,
      add_apply, conjSchwartz_apply]
  · ext1
    · ext x; simp [add_apply, smul_apply, schwartzMul_apply]; ring
    · ext x; simp [add_apply, smul_apply, schwartzMul_apply]; ring
    · ext x; simp [add_apply, smul_apply, schwartzMul_apply]; ring
    · simp

theorem hasVarGrad_kgwH1 : HasVarGrad (kgwH1 (E := E)) :=
  HasVarGrad.of_forall hasVarGradAt_kgwH1

theorem hasVarGrad_kgwHam (ε : ℝ) : HasVarGrad (kgwHam (E := E) ε) :=
  hasVarGrad_kgwH0.add (hasVarGrad_kgwH1.const_mul (ε : ℂ))

/-- Variational gradient of the real canonical KGW Hamiltonian `kgwRealHam ε`, recovering the exact
Euler--Lagrange / Hamilton derivatives `u - ε Δu + 2 ε ϕ u`, `p_u`, `-ε Δϕ + ε u²`, and `p_ϕ`. -/
theorem hasRealVarGradAt_kgwRealHam (ε : ℝ) (r : RealFieldPhaseSpace E) :
    HasRealVarGradAt (kgwRealHam ε)
      ⟨ofRealSchwartz r.1 - (ε : ℂ) • Δ (ofRealSchwartz r.1) +
          (2 * ε : ℂ) • schwartzMul (ofRealSchwartz r.2.2.1) (ofRealSchwartz r.1),
       ofRealSchwartz r.2.1,
       -(ε : ℂ) • Δ (ofRealSchwartz r.2.2.1) +
          (ε : ℂ) • schwartzMul (ofRealSchwartz r.1) (ofRealSchwartz r.1),
       ofRealSchwartz r.2.2.2⟩ r := by
  have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hpull := (((hasVarGradAt_kgwH0 (birkhoffCLE r)).add
    ((hasVarGradAt_kgwH1 (birkhoffCLE r)).const_mul (ε : ℂ))).comp_birkhoffCLE).congr
    fun r' ↦ kgwHam_birkhoffCLE ε r'
  have hr2 : (2 : ℝ) * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
    field_simp [h2]; exact (Real.sq_sqrt zero_le_two).symm
  have htwo : (2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (Real.sqrt 2 : ℂ) := by exact_mod_cast hr2
  have hsum : (birkhoffCLE r).1 + conjSchwartz (birkhoffCLE r).1 =
      Real.sqrt 2 • ofRealSchwartz r.1 := by
    ext x
    simp only [birkhoffCLE_fst, add_apply, smul_apply, conjSchwartz_apply, ofRealSchwartz_apply,
      smul_eq_mul, Complex.real_smul, star_mul', star_add, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I, one_div]
    calc
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((r.1 x : ℂ) + Complex.I * (r.2.1 x : ℂ)) +
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((r.1 x : ℂ) + -Complex.I * (r.2.1 x : ℂ))
        = ((2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * (r.1 x : ℂ) := by ring
      _ = (Real.sqrt 2 : ℂ) * (r.1 x : ℂ) := by rw [htwo]
  have hdiff : conjSchwartz (birkhoffCLE r).1 - (birkhoffCLE r).1 =
      (-(Complex.I * (Real.sqrt 2 : ℂ))) • ofRealSchwartz r.2.1 := by
    ext x
    simp only [birkhoffCLE_fst, sub_apply, smul_apply, add_apply, conjSchwartz_apply,
      ofRealSchwartz_apply, smul_eq_mul, star_mul', star_add, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I, one_div]
    calc
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((r.1 x : ℂ) + -Complex.I * (r.2.1 x : ℂ)) -
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((r.1 x : ℂ) + Complex.I * (r.2.1 x : ℂ))
        = -Complex.I * ((2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * (r.2.1 x : ℂ) := by ring
      _ = -(Complex.I * (Real.sqrt 2 : ℂ)) * (r.2.1 x : ℂ) := by rw [htwo]; ring
  have hinv : (((1 / Real.sqrt 2 : ℝ) : ℂ)) * (Real.sqrt 2 : ℂ) = 1 := by
    have hr : (1 / Real.sqrt 2 : ℝ) * Real.sqrt 2 = 1 := one_div_mul_cancel h2
    exact_mod_cast hr
  have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt zero_le_two
  convert hpull using 1
  symm
  ext1
  · ext x
    have hsumx := congrArg (· x) hsum
    have hlap : Δ ((birkhoffCLE r).1 + conjSchwartz (birkhoffCLE r).1) =
        Real.sqrt 2 • Δ (ofRealSchwartz r.1) := by
      rw [hsum]
      exact (LineDeriv.laplacianCLM ℝ E 𝓢(E, ℂ)).map_smul (Real.sqrt 2) (ofRealSchwartz r.1)
    have hlapx := congrArg (· x) hlap
    simp only [VarGrad.add_dPsi, VarGrad.add_dPsiConj, VarGrad.smul_dPsi, VarGrad.smul_dPsiConj,
      smul_apply, add_apply, sub_apply, schwartzMul_apply, birkhoffCLE_snd_fst, smul_eq_mul]
    simp only [add_apply, smul_apply, Complex.real_smul] at hsumx hlapx
    have hsumx' : conjSchwartz (birkhoffCLE r).1 x + (birkhoffCLE r).1 x =
        (Real.sqrt 2 : ℂ) * ofRealSchwartz r.1 x := by rw [add_comm]; exact hsumx
    calc
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          ((conjSchwartz (birkhoffCLE r).1 x +
            (ε : ℂ) * (-(1 / 2 : ℂ) * Δ ((birkhoffCLE r).1 + conjSchwartz (birkhoffCLE r).1) x +
              ofRealSchwartz r.2.2.1 x *
                ((birkhoffCLE r).1 x + conjSchwartz (birkhoffCLE r).1 x))) +
           ((birkhoffCLE r).1 x +
            (ε : ℂ) * (-(1 / 2 : ℂ) * Δ ((birkhoffCLE r).1 + conjSchwartz (birkhoffCLE r).1) x +
              ofRealSchwartz r.2.2.1 x *
                ((birkhoffCLE r).1 x + conjSchwartz (birkhoffCLE r).1 x))))
        = ((1 / Real.sqrt 2 : ℝ) : ℂ) *
            ((conjSchwartz (birkhoffCLE r).1 x + (birkhoffCLE r).1 x) -
             (ε : ℂ) * Δ ((birkhoffCLE r).1 + conjSchwartz (birkhoffCLE r).1) x +
             (2 : ℂ) * (ε : ℂ) * ofRealSchwartz r.2.2.1 x *
               ((birkhoffCLE r).1 x + conjSchwartz (birkhoffCLE r).1 x)) := by ring
      _ = (((1 / Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt 2 : ℂ)) *
            (ofRealSchwartz r.1 x - (ε : ℂ) * Δ (ofRealSchwartz r.1) x +
             (2 * ε : ℂ) * (ofRealSchwartz r.2.2.1 x * ofRealSchwartz r.1 x)) := by
            rw [hsumx', hlapx, hsumx]; ring
      _ = ofRealSchwartz r.1 x - (ε : ℂ) * Δ (ofRealSchwartz r.1) x +
            (2 * ε : ℂ) * (ofRealSchwartz r.2.2.1 x * ofRealSchwartz r.1 x) := by
            rw [hinv, one_mul]
  · ext x
    have hdiffx := congrArg (· x) hdiff
    simp only [sub_apply, smul_apply, smul_eq_mul] at hdiffx
    simp only [VarGrad.add_dPsi, VarGrad.add_dPsiConj, VarGrad.smul_dPsi, VarGrad.smul_dPsiConj,
      smul_apply, sub_apply, add_apply, schwartzMul_apply, smul_eq_mul]
    calc
      Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          ((conjSchwartz (birkhoffCLE r).1 x +
            (ε : ℂ) * (-(1 / 2 : ℂ) * Δ ((birkhoffCLE r).1 + conjSchwartz (birkhoffCLE r).1) x +
              ofRealSchwartz (birkhoffCLE r).2.1 x *
                ((birkhoffCLE r).1 x + conjSchwartz (birkhoffCLE r).1 x))) -
           ((birkhoffCLE r).1 x +
            (ε : ℂ) * (-(1 / 2 : ℂ) * Δ ((birkhoffCLE r).1 + conjSchwartz (birkhoffCLE r).1) x +
              ofRealSchwartz (birkhoffCLE r).2.1 x *
                ((birkhoffCLE r).1 x + conjSchwartz (birkhoffCLE r).1 x))))
        = Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ) *
            (conjSchwartz (birkhoffCLE r).1 x - (birkhoffCLE r).1 x) := by ring
      _ = (-Complex.I * Complex.I) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt 2 : ℂ)) *
            ofRealSchwartz r.2.1 x := by rw [hdiffx]; ring
      _ = ofRealSchwartz r.2.1 x := by rw [hinv]; simp
  · ext x
    have hsumx := congrArg (· x) hsum
    simp only [add_apply, smul_apply, Complex.real_smul] at hsumx
    simp only [VarGrad.add_dPhi, VarGrad.smul_dPhi, zero_add, smul_apply, add_apply, neg_apply,
      schwartzMul_apply, birkhoffCLE_snd_fst, smul_eq_mul]
    rw [hsumx]
    calc
      (ε : ℂ) * (-Δ (ofRealSchwartz r.2.2.1) x +
          (1 / 2 : ℂ) * ((Real.sqrt 2 : ℂ) * ofRealSchwartz r.1 x *
            ((Real.sqrt 2 : ℂ) * ofRealSchwartz r.1 x)))
        = -(ε : ℂ) * Δ (ofRealSchwartz r.2.2.1) x +
            (ε : ℂ) * (1 / 2 : ℂ) * ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) *
              (ofRealSchwartz r.1 x * ofRealSchwartz r.1 x) := by ring
      _ = -(ε : ℂ) * Δ (ofRealSchwartz r.2.2.1) x +
            (ε : ℂ) * (ofRealSchwartz r.1 x * ofRealSchwartz r.1 x) := by rw [hsq2]; ring
  · ext x; simp

/-- Decoupling of the harmonic-oscillator and free-particle Hamiltonians `{h, k} = 0` in Birkhoff
coordinates (`main.tex` `\eqref{eq:H0structure}`). -/
@[simp] theorem fieldPoissonBracket_kgwH_kgwK (w : BirkhoffPhaseSpace E) :
    fieldPoissonBracket kgwH kgwK w = 0 := by
  simp [fieldPoissonBracket_def]

/-- Decoupling `{k, h} = 0` in Birkhoff coordinates. -/
@[simp] theorem fieldPoissonBracket_kgwK_kgwH (w : BirkhoffPhaseSpace E) :
    fieldPoissonBracket kgwK kgwH w = 0 := by
  simp [fieldPoissonBracket_def]

/-- Decoupling `{h, k} = 0` in real canonical coordinates (`main.tex` `\eqref{eq:H0structure}`). -/
@[simp] theorem realPoissonBracket_kgwRealH_kgwRealK (r : RealFieldPhaseSpace E) :
    realPoissonBracket kgwRealH kgwRealK r = 0 := by
  have heqH : kgwRealH (E := E) = kgwH ∘ birkhoffCLE := funext fun r' ↦ (kgwH_birkhoffCLE r').symm
  have heqK : kgwRealK (E := E) = kgwK ∘ birkhoffCLE := funext fun r' ↦ (kgwK_birkhoffCLE r').symm
  rw [heqH, heqK, realPoissonBracket_comp_birkhoffCLE hasVarGrad_kgwH hasVarGrad_kgwK,
    fieldPoissonBracket_kgwH_kgwK]

end KGWHamiltonians

end BirkhoffEquivalence

end Papers.arxiv_2504_20576
