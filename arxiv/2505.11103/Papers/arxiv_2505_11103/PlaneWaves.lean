module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Apetrii, Emilian Bulgariu,
   Ionel-Dumitrel Ghiba, Hassam Khan, Patrizio Neff, "Propagation of Love waves in linear
   elastic isotropic Cosserat materials", arXiv:2505.11103, https://arxiv.org/abs/2505.11103,
   DOI: https://doi.org/10.1098/rspa.2025.0433. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11103.CosseratModel
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bulk Antiplane Plane Waves and Proposition 2.1

Formalization of Section 2.2 (Proposition 2.1, Eq. (2.11)) of `arXiv:2505.11103v2`, proved under
standard Lean axioms.

## Main declarations

- **Complex Cosserat PDE & Re/Im splitting (Eq. (2.6))**:
  `partialDerivComplex`, `SatisfiesComplexCosseratPDE`, `satisfiesComplexCosseratPDE_iff_re_im`.
- **Plane-wave ansatz, algebraic reduction & planar isotropy (Eqs. (2.7), (2.8), (4.19))**:
  `planeWavePhase`, `planeWaveU`, `planeWaveTheta`, `acousticMatrixQ2Planar`,
  `satisfiesComplexCosseratPDE_planeWave_iff`, `planarDirNorm`, `planarRotationMatrix`,
  `planarRotationMatrix_congr_acousticMatrixQ2Planar`.
- **Proposition 2.1 (Eq. (2.11))**:
  `AdmitsOnlyRealPositivePlaneWaves`, `posDef_acousticMatrixQ2_of_waveConditions`,
  `posDef_acousticMatrixTildeQ2_of_waveConditions`, `prop_real_plane_waves_of_waveConditions`,
  `admitsOnlyRealPositivePlaneWaves_iff_conditions`,
  `hasWaveConditions_iff_planeWaves_and_elliptic`, `zeroCurvatureCosseratMaterial`,
  `counterexample_prop_real_plane_waves_necessity`.

## Formalization Notes

- **Proposition 2.1 (`arXiv:2505.11103v2`, lines 277–282)**: Sufficiency of Eq. (2.11)
  (`M.HasWaveConditions`) for `AdmitsOnlyRealPositivePlaneWaves` holds as stated
  (`prop_real_plane_waves_of_waveConditions`), whereas the unguarded converse omits two degenerate
  regimes that also admit only real positive `ω²` for every `k > 0`: uncoupled classical shear
  (`μ_c = 0`, `μ_e > 0`, `α₁ + α₂ > 0`, `2 α₁ + α₃ > 0`) and coupled zero-curvature Cosserat
  solids (`μ_e > 0`, `μ_c > 0`, `α₁ + α₂ = 0` or `2 α₁ + α₃ = 0`, witnessed by
  `zeroCurvatureCosseratMaterial` in `counterexample_prop_real_plane_waves_necessity`). The sharp
  equivalence is proved in `admitsOnlyRealPositivePlaneWaves_iff_conditions`, and Eq. (2.11) is
  recovered in `hasWaveConditions_iff_planeWaves_and_elliptic` by adjoining `μ_c ≠ 0`,
  `α₁ + α₂ ≠ 0`, and `2 α₁ + α₃ ≠ 0`.
-/

public section

namespace Papers.arxiv_2505_11103

open Matrix

/-! ### Section 2.2: Complex Cosserat PDE and Re/Im Splitting -/

/-- Coordinate partial derivative `∂g/∂x_l` of a complex-valued scalar field `g` on `ℝ³`. -/
@[nolint defsWithUnderscore]
noncomputable def partialDerivComplex (l : Fin 3) (g : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) : ℂ :=
  deriv (fun s : ℝ ↦ g (Function.update x l s)) (x l)
theorem partialDerivComplex_def (l : Fin 3) (g : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) :
    partialDerivComplex l g x = deriv (fun s : ℝ ↦ g (Function.update x l s)) (x l) := by rfl
@[simp, grind =] theorem partialDerivComplex_apply (l : Fin 3) (g : (Fin 3 → ℝ) → ℂ)
    (x : Fin 3 → ℝ) :
    partialDerivComplex l g x = deriv (fun s : ℝ ↦ g (Function.update x l s)) (x l) := by rfl

/-- Complexified 3D isotropic Cosserat equations of motion (Eq. (2.6)) on `Ω ⊆ ℝ³`. -/
@[nolint defsWithUnderscore]
def SatisfiesComplexCosseratPDE (M : CosseratMaterial)
    (u ϑ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℂ)) (Ω : Set (Fin 3 → ℝ)) : Prop :=
  ∀ x ∈ Ω, ∀ t : ℝ, ∀ i : Fin 3,
    (M.ρ : ℂ) * deriv (deriv (fun τ : ℝ ↦ u x τ i)) t = ((M.μ_e + M.μ_c : ℝ) : ℂ) *
        (∑ l : Fin 3, partialDerivComplex l (partialDerivComplex l (fun y ↦ u y t i)) x) +
      ((M.μ_e - M.μ_c + M.«λ_e» : ℝ) : ℂ) *
        (∑ l : Fin 3, partialDerivComplex l (partialDerivComplex i (fun y ↦ u y t l)) x) +
      (2 * M.μ_c : ℂ) * (∑ l : Fin 3, ∑ s : Fin 3,
        (leviCivita3 i l s : ℂ) * partialDerivComplex l (fun y ↦ ϑ y t s) x) ∧
    ((M.ρ * M.j * M.μ_e * M.τ_c ^ 2 : ℝ) : ℂ) * deriv (deriv (fun τ : ℝ ↦ ϑ x τ i)) t =
      ((M.μ_e * M.L_c ^ 2 : ℝ) : ℂ) * (((M.α₁ + M.α₂ : ℝ) : ℂ) *
          (∑ l : Fin 3, partialDerivComplex l (partialDerivComplex l (fun y ↦ ϑ y t i)) x) +
        ((M.α₁ - M.α₂ + M.α₃ : ℝ) : ℂ) *
          (∑ l : Fin 3, partialDerivComplex l (partialDerivComplex i (fun y ↦ ϑ y t l)) x)) +
      (2 * M.μ_c : ℂ) * (∑ l : Fin 3, ∑ s : Fin 3,
        (leviCivita3 i s l : ℂ) * partialDerivComplex s (fun y ↦ u y t l) x) -
      (4 * M.μ_c : ℂ) * ϑ x t i
theorem satisfiesComplexCosseratPDE_def (M : CosseratMaterial)
    (u ϑ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℂ)) (Ω : Set (Fin 3 → ℝ)) :
    SatisfiesComplexCosseratPDE M u ϑ Ω = ∀ x ∈ Ω, ∀ t : ℝ, ∀ i : Fin 3,
      (M.ρ : ℂ) * deriv (deriv (fun τ : ℝ ↦ u x τ i)) t = ((M.μ_e + M.μ_c : ℝ) : ℂ) *
          (∑ l : Fin 3, partialDerivComplex l (partialDerivComplex l (fun y ↦ u y t i)) x) +
        ((M.μ_e - M.μ_c + M.«λ_e» : ℝ) : ℂ) *
          (∑ l : Fin 3, partialDerivComplex l (partialDerivComplex i (fun y ↦ u y t l)) x) +
        (2 * M.μ_c : ℂ) * (∑ l : Fin 3, ∑ s : Fin 3,
          (leviCivita3 i l s : ℂ) * partialDerivComplex l (fun y ↦ ϑ y t s) x) ∧
      ((M.ρ * M.j * M.μ_e * M.τ_c ^ 2 : ℝ) : ℂ) * deriv (deriv (fun τ : ℝ ↦ ϑ x τ i)) t =
        ((M.μ_e * M.L_c ^ 2 : ℝ) : ℂ) * (((M.α₁ + M.α₂ : ℝ) : ℂ) *
            (∑ l : Fin 3, partialDerivComplex l (partialDerivComplex l (fun y ↦ ϑ y t i)) x) +
          ((M.α₁ - M.α₂ + M.α₃ : ℝ) : ℂ) *
            (∑ l : Fin 3, partialDerivComplex l (partialDerivComplex i (fun y ↦ ϑ y t l)) x)) +
        (2 * M.μ_c : ℂ) * (∑ l : Fin 3, ∑ s : Fin 3,
          (leviCivita3 i s l : ℂ) * partialDerivComplex s (fun y ↦ u y t l) x) -
        (4 * M.μ_c : ℂ) * ϑ x t i := by rfl
@[simp, grind =] theorem satisfiesComplexCosseratPDE_iff (M : CosseratMaterial)
    (u ϑ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℂ)) (Ω : Set (Fin 3 → ℝ)) :
    SatisfiesComplexCosseratPDE M u ϑ Ω ↔ ∀ x ∈ Ω, ∀ t : ℝ, ∀ i : Fin 3,
      (M.ρ : ℂ) * deriv (deriv (fun τ : ℝ ↦ u x τ i)) t = ((M.μ_e + M.μ_c : ℝ) : ℂ) *
          (∑ l : Fin 3, partialDerivComplex l (partialDerivComplex l (fun y ↦ u y t i)) x) +
        ((M.μ_e - M.μ_c + M.«λ_e» : ℝ) : ℂ) *
          (∑ l : Fin 3, partialDerivComplex l (partialDerivComplex i (fun y ↦ u y t l)) x) +
        (2 * M.μ_c : ℂ) * (∑ l : Fin 3, ∑ s : Fin 3,
          (leviCivita3 i l s : ℂ) * partialDerivComplex l (fun y ↦ ϑ y t s) x) ∧
      ((M.ρ * M.j * M.μ_e * M.τ_c ^ 2 : ℝ) : ℂ) * deriv (deriv (fun τ : ℝ ↦ ϑ x τ i)) t =
        ((M.μ_e * M.L_c ^ 2 : ℝ) : ℂ) * (((M.α₁ + M.α₂ : ℝ) : ℂ) *
            (∑ l : Fin 3, partialDerivComplex l (partialDerivComplex l (fun y ↦ ϑ y t i)) x) +
          ((M.α₁ - M.α₂ + M.α₃ : ℝ) : ℂ) *
            (∑ l : Fin 3, partialDerivComplex l (partialDerivComplex i (fun y ↦ ϑ y t l)) x)) +
        (2 * M.μ_c : ℂ) * (∑ l : Fin 3, ∑ s : Fin 3,
          (leviCivita3 i s l : ℂ) * partialDerivComplex s (fun y ↦ u y t l) x) -
        (4 * M.μ_c : ℂ) * ϑ x t i := by rfl

private lemma re_deriv_of_diff {f : ℝ → ℂ} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    (deriv f t).re = deriv (fun s : ℝ ↦ (f s).re) t :=
  ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt).deriv).symm
private lemma im_deriv_of_diff {f : ℝ → ℂ} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    (deriv f t).im = deriv (fun s : ℝ ↦ (f s).im) t :=
  ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt).deriv).symm
private lemma re_im_deriv_deriv {f : ℝ → ℂ} {t : ℝ}
    (hf1 : Differentiable ℝ f) (hf2 : DifferentiableAt ℝ (deriv f) t) :
    (deriv (deriv f) t).re = deriv (deriv (fun s : ℝ ↦ (f s).re)) t ∧
      (deriv (deriv f) t).im = deriv (deriv (fun s : ℝ ↦ (f s).im)) t :=
  ⟨by rw [re_deriv_of_diff hf2, show (fun s ↦ (deriv f s).re) = deriv (fun s ↦ (f s).re) from
        funext fun s ↦ re_deriv_of_diff (hf1 s)],
   by rw [im_deriv_of_diff hf2, show (fun s ↦ (deriv f s).im) = deriv (fun s ↦ (f s).im) from
        funext fun s ↦ im_deriv_of_diff (hf1 s)]⟩
private lemma re_im_partialDerivComplex {g : (Fin 3 → ℝ) → ℂ} {x : Fin 3 → ℝ} {l : Fin 3}
    (hg : DifferentiableAt ℝ (fun s : ℝ ↦ g (Function.update x l s)) (x l)) :
    (partialDerivComplex l g x).re = partialDeriv l (fun y ↦ (g y).re) x ∧
      (partialDerivComplex l g x).im = partialDeriv l (fun y ↦ (g y).im) x := by
  simp only [partialDerivComplex_apply, partialDeriv_apply]
  exact ⟨re_deriv_of_diff hg, im_deriv_of_diff hg⟩
private lemma re_im_partialDerivComplex₂ {g : (Fin 3 → ℝ) → ℂ} {x : Fin 3 → ℝ} {l m : Fin 3}
    (hg₁ : ∀ s : ℝ, DifferentiableAt ℝ
      (fun r : ℝ ↦ g (Function.update (Function.update x l s) m r)) (Function.update x l s m))
    (hg₂ : DifferentiableAt ℝ
      (fun s : ℝ ↦ partialDerivComplex m g (Function.update x l s)) (x l)) :
    (partialDerivComplex l (partialDerivComplex m g) x).re =
      partialDeriv l (partialDeriv m (fun y ↦ (g y).re)) x ∧
    (partialDerivComplex l (partialDerivComplex m g) x).im =
      partialDeriv l (partialDeriv m (fun y ↦ (g y).im)) x :=
  ⟨by rw [partialDerivComplex_apply, partialDeriv_apply, re_deriv_of_diff hg₂, show
        (fun s ↦ (partialDerivComplex m g (Function.update x l s)).re) =
          fun s ↦ partialDeriv m (fun y ↦ (g y).re) (Function.update x l s) from
        funext fun s ↦ (re_im_partialDerivComplex (hg₁ s)).1],
   by rw [partialDerivComplex_apply, partialDeriv_apply, im_deriv_of_diff hg₂, show
        (fun s ↦ (partialDerivComplex m g (Function.update x l s)).im) =
          fun s ↦ partialDeriv m (fun y ↦ (g y).im) (Function.update x l s) from
        funext fun s ↦ (re_im_partialDerivComplex (hg₁ s)).2]⟩
private lemma forall4_and {α β γ : Type*} {P : α → Prop} {Q R : α → β → γ → Prop} :
    ((∀ a, P a → ∀ b c, Q a b c) ∧ (∀ a, P a → ∀ b c, R a b c)) ↔
      ∀ a, P a → ∀ b c, Q a b c ∧ R a b c :=
  ⟨fun ⟨h1, h2⟩ a ha b c ↦ ⟨h1 a ha b c, h2 a ha b c⟩,
   fun h ↦ ⟨fun a ha b c ↦ (h a ha b c).1, fun a ha b c ↦ (h a ha b c).2⟩⟩

/-- Under coordinate-wise `C²` regularity, a complex field `(u, ϑ)` solves the complexified
Cosserat PDE if and only if both its real and imaginary parts solve the real Cosserat PDE. -/
theorem satisfiesComplexCosseratPDE_iff_re_im (M : CosseratMaterial)
    {u ϑ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℂ)} {Ω : Set (Fin 3 → ℝ)}
    (hu_t : ∀ x ∈ Ω, ∀ t : ℝ, ∀ i : Fin 3, Differentiable ℝ (fun τ : ℝ ↦ u x τ i) ∧
      DifferentiableAt ℝ (deriv (fun τ : ℝ ↦ u x τ i)) t)
    (hϑ_t : ∀ x ∈ Ω, ∀ t : ℝ, ∀ i : Fin 3, Differentiable ℝ (fun τ : ℝ ↦ ϑ x τ i) ∧
      DifferentiableAt ℝ (deriv (fun τ : ℝ ↦ ϑ x τ i)) t)
    (hu_x : ∀ x ∈ Ω, ∀ t : ℝ, ∀ i l m : Fin 3, (∀ s : ℝ, DifferentiableAt ℝ
        (fun r : ℝ ↦ u (Function.update (Function.update x l s) m r) t i)
        (Function.update x l s m)) ∧ DifferentiableAt ℝ
        (fun s : ℝ ↦ partialDerivComplex m (fun y ↦ u y t i) (Function.update x l s)) (x l))
    (hϑ_x : ∀ x ∈ Ω, ∀ t : ℝ, ∀ i l m : Fin 3, (∀ s : ℝ, DifferentiableAt ℝ
        (fun r : ℝ ↦ ϑ (Function.update (Function.update x l s) m r) t i)
        (Function.update x l s m)) ∧ DifferentiableAt ℝ
        (fun s : ℝ ↦ partialDerivComplex m (fun y ↦ ϑ y t i) (Function.update x l s)) (x l)) :
    SatisfiesComplexCosseratPDE M u ϑ Ω ↔
      SatisfiesCosseratPDE M (fun x t i ↦ (u x t i).re) (fun x t i ↦ (ϑ x t i).re) Ω ∧
      SatisfiesCosseratPDE M (fun x t i ↦ (u x t i).im) (fun x t i ↦ (ϑ x t i).im) Ω := by
  rw [satisfiesComplexCosseratPDE_iff M, satisfiesCosseratPDE_iff M, satisfiesCosseratPDE_iff M,
    forall4_and]
  have h1_u (x) (hx : x ∈ Ω) (t i l) := re_im_partialDerivComplex (g := fun y ↦ u y t i)
    (by simpa [Function.update_eq_self] using (hu_x x hx t i l l).1 (x l))
  have h1_ϑ (x) (hx : x ∈ Ω) (t i l) := re_im_partialDerivComplex (g := fun y ↦ ϑ y t i)
    (by simpa [Function.update_eq_self] using (hϑ_x x hx t i l l).1 (x l))
  refine forall_congr' fun x ↦ imp_congr_right fun hx ↦ forall_congr' fun t ↦
    forall_congr' fun i ↦ ?_
  rw [Complex.ext_iff, Complex.ext_iff]; simp only [Fin.sum_univ_three, Complex.add_re,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
    Complex.im_ofNat, Complex.add_im, Complex.sub_im, Complex.mul_im, zero_mul, mul_zero,
    sub_zero, add_zero, (re_im_deriv_deriv (hu_t x hx t i).1 (hu_t x hx t i).2).1,
    (re_im_deriv_deriv (hu_t x hx t i).1 (hu_t x hx t i).2).2,
    (re_im_deriv_deriv (hϑ_t x hx t i).1 (hϑ_t x hx t i).2).1,
    (re_im_deriv_deriv (hϑ_t x hx t i).1 (hϑ_t x hx t i).2).2,
    (re_im_partialDerivComplex₂ (hu_x x hx t _ _ _).1 (hu_x x hx t _ _ _).2).1,
    (re_im_partialDerivComplex₂ (hu_x x hx t _ _ _).1 (hu_x x hx t _ _ _).2).2,
    (re_im_partialDerivComplex₂ (hϑ_x x hx t _ _ _).1 (hϑ_x x hx t _ _ _).2).1,
    (re_im_partialDerivComplex₂ (hϑ_x x hx t _ _ _).1 (hϑ_x x hx t _ _ _).2).2,
    (h1_u x hx t _ _).1, (h1_u x hx t _ _).2, (h1_ϑ x hx t _ _).1, (h1_ϑ x hx t _ _).2]; tauto

/-! ### Section 2.2 (Eqs. (2.7), (2.8)): Plane-Wave Ansatz & Reduction -/

/-- Harmonic plane-wave phase `exp(i (k ⟨ξ, x⟩ - ω t))`. -/
@[nolint defsWithUnderscore]
noncomputable def planeWavePhase (ξ : Fin 3 → ℝ) (k : ℝ) (ω : ℂ) (x : Fin 3 → ℝ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (((k * (ξ ⬝ᵥ x) : ℝ) : ℂ) - ω * (t : ℂ)))
theorem planeWavePhase_def (ξ : Fin 3 → ℝ) (k : ℝ) (ω : ℂ) (x : Fin 3 → ℝ) (t : ℝ) :
    planeWavePhase ξ k ω x t =
      Complex.exp (Complex.I * (((k * (ξ ⬝ᵥ x) : ℝ) : ℂ) - ω * (t : ℂ))) := by rfl
@[simp, grind =] theorem planeWavePhase_apply (ξ : Fin 3 → ℝ) (k : ℝ) (ω : ℂ)
    (x : Fin 3 → ℝ) (t : ℝ) : planeWavePhase ξ k ω x t =
      Complex.exp (Complex.I * (((k * (ξ ⬝ᵥ x) : ℝ) : ℂ) - ω * (t : ℂ))) := by rfl
theorem planeWavePhase_ne_zero (ξ : Fin 3 → ℝ) (k : ℝ) (ω : ℂ) (x : Fin 3 → ℝ) (t : ℝ) :
    planeWavePhase ξ k ω x t ≠ 0 := Complex.exp_ne_zero _

private lemma hasDerivAt_planeWavePhase_time (ξ : Fin 3 → ℝ) (k : ℝ) (ω : ℂ)
    (x : Fin 3 → ℝ) (t : ℝ) : HasDerivAt (fun τ : ℝ ↦ planeWavePhase ξ k ω x τ)
      ((-Complex.I * ω) * planeWavePhase ξ k ω x t) t := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ ω * (τ : ℂ)) (ω * 1) t :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).const_mul ω
  have hexp : HasDerivAt (fun τ : ℝ ↦ planeWavePhase ξ k ω x τ)
      (planeWavePhase ξ k ω x t * (Complex.I * -(ω * 1))) t :=
    (Complex.hasDerivAt_exp _).comp t ((h1.const_sub (((k * (ξ ⬝ᵥ x) : ℝ) : ℂ))).const_mul
      Complex.I)
  convert hexp using 1; ring
private lemma deriv_deriv_const_planeWavePhase (ξ : Fin 3 → ℝ) (k : ℝ) (ω : ℂ) (c : ℂ)
    (x : Fin 3 → ℝ) (t : ℝ) :
    deriv (deriv (fun τ : ℝ ↦ c * planeWavePhase ξ k ω x τ)) t =
      -(ω ^ 2) * c * planeWavePhase ξ k ω x t := by
  have hd (τ) : deriv (fun s ↦ c * planeWavePhase ξ k ω x s) τ =
      c * ((-Complex.I * ω) * planeWavePhase ξ k ω x τ) := by
    rw [deriv_const_mul c (hasDerivAt_planeWavePhase_time ξ k ω x τ).differentiableAt,
      (hasDerivAt_planeWavePhase_time ξ k ω x τ).deriv]
  rw [funext hd,
    deriv_const_mul c ((hasDerivAt_planeWavePhase_time ξ k ω x t).differentiableAt.const_mul _),
    deriv_const_mul _ (hasDerivAt_planeWavePhase_time ξ k ω x t).differentiableAt,
    (hasDerivAt_planeWavePhase_time ξ k ω x t).deriv]
  linear_combination (ω ^ 2 * c * planeWavePhase ξ k ω x t) * Complex.I_sq
private lemma hasDerivAt_planeWavePhase_space (ξ : Fin 3 → ℝ) (k : ℝ) (ω : ℂ)
    (x : Fin 3 → ℝ) (t : ℝ) (l : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ planeWavePhase ξ k ω (Function.update x l s) t)
      ((Complex.I * (k : ℂ) * (ξ l : ℂ)) * planeWavePhase ξ k ω x t) (x l) := by
  have hfun : (fun s : ℝ ↦ ξ ⬝ᵥ Function.update x l s) =
      fun s : ℝ ↦ ξ ⬝ᵥ x + ξ l * (s - x l) := funext fun s ↦ by
    simp only [dotProduct, Fin.sum_univ_three]; fin_cases l <;> simp [Function.update] <;> ring
  have hdot : HasDerivAt (fun s : ℝ ↦ ξ ⬝ᵥ Function.update x l s) (ξ l) (x l) := by
    rw [hfun]; simpa [mul_one] using
      (((hasDerivAt_id (x l)).sub_const (x l)).const_mul (ξ l)).const_add (ξ ⬝ᵥ x)
  have hc : HasDerivAt (fun s : ℝ ↦ ((k * (ξ ⬝ᵥ Function.update x l s) : ℝ) : ℂ))
      ((k * ξ l : ℝ) : ℂ) (x l) :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (x l) (hdot.const_mul k)
  have hexp : HasDerivAt (fun s : ℝ ↦ planeWavePhase ξ k ω (Function.update x l s) t)
      (planeWavePhase ξ k ω (Function.update x l (x l)) t *
        (Complex.I * ((k * ξ l : ℝ) : ℂ))) (x l) :=
    (Complex.hasDerivAt_exp _).comp (x l) ((hc.sub_const (ω * (t : ℂ))).const_mul Complex.I)
  convert hexp using 1; rw [Function.update_eq_self, Complex.ofReal_mul]; ring
private lemma partialDerivComplex_const_planeWavePhase (ξ : Fin 3 → ℝ) (k : ℝ) (ω : ℂ) (c : ℂ)
    (x : Fin 3 → ℝ) (t : ℝ) (l : Fin 3) :
    partialDerivComplex l (fun y ↦ c * planeWavePhase ξ k ω y t) x =
      c * (Complex.I * (k : ℂ) * (ξ l : ℂ)) * planeWavePhase ξ k ω x t := by
  rw [partialDerivComplex_apply,
    deriv_const_mul c (hasDerivAt_planeWavePhase_space ξ k ω x t l).differentiableAt,
    (hasDerivAt_planeWavePhase_space ξ k ω x t l).deriv]; ring
private lemma partialDerivComplex₂_const_planeWavePhase (ξ : Fin 3 → ℝ) (k : ℝ) (ω : ℂ) (c : ℂ)
    (x : Fin 3 → ℝ) (t : ℝ) (l m : Fin 3) :
    partialDerivComplex l (partialDerivComplex m (fun y ↦ c * planeWavePhase ξ k ω y t)) x =
      -c * ((k : ℂ) ^ 2 * (ξ l : ℂ) * (ξ m : ℂ)) * planeWavePhase ξ k ω x t := by
  rw [show partialDerivComplex m (fun y ↦ c * planeWavePhase ξ k ω y t) =
      fun y ↦ c * (Complex.I * (k : ℂ) * (ξ m : ℂ)) * planeWavePhase ξ k ω y t from
    funext fun y ↦ partialDerivComplex_const_planeWavePhase ξ k ω c y t m,
    partialDerivComplex_const_planeWavePhase]
  linear_combination (c * ((k : ℂ) ^ 2 * (ξ l : ℂ) * (ξ m : ℂ)) * planeWavePhase ξ k ω x t) *
    Complex.I_sq

/-- Antiplane displacement ansatz `u(x, t) = (0, 0, û₃)ᵀ exp(i(k⟨ξ,x⟩ - ωt))` (Eq. (2.7)). -/
@[nolint defsWithUnderscore]
noncomputable def planeWaveU (ξ : Fin 3 → ℝ) (k : ℝ) (ω : ℂ) (w : Fin 3 → ℂ)
    (x : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℂ := ![0, 0, w 0 * planeWavePhase ξ k ω x t]
theorem planeWaveU_def (ξ : Fin 3 → ℝ) (k : ℝ) (ω : ℂ) (w : Fin 3 → ℂ) (x : Fin 3 → ℝ) (t : ℝ) :
    planeWaveU ξ k ω w x t = ![0, 0, w 0 * planeWavePhase ξ k ω x t] := by rfl
@[simp, grind =] theorem planeWaveU_apply_zero (ξ : Fin 3 → ℝ) (k : ℝ) (ω : ℂ) (w : Fin 3 → ℂ)
    (x : Fin 3 → ℝ) (t : ℝ) : planeWaveU ξ k ω w x t 0 = 0 := by rfl
@[simp, grind =] theorem planeWaveU_apply_one (ξ : Fin 3 → ℝ) (k : ℝ) (ω : ℂ) (w : Fin 3 → ℂ)
    (x : Fin 3 → ℝ) (t : ℝ) : planeWaveU ξ k ω w x t 1 = 0 := by rfl
@[simp, grind =] theorem planeWaveU_apply_two (ξ : Fin 3 → ℝ) (k : ℝ) (ω : ℂ) (w : Fin 3 → ℂ)
    (x : Fin 3 → ℝ) (t : ℝ) : planeWaveU ξ k ω w x t 2 = w 0 * planeWavePhase ξ k ω x t := by rfl

/-- Microrotation ansatz `ϑ(x, t) = i (ϑ̂₁, ϑ̂₂, 0)ᵀ exp(i(k⟨ξ,x⟩ - ωt))` (Eq. (2.7)). -/
@[nolint defsWithUnderscore]
noncomputable def planeWaveTheta (ξ : Fin 3 → ℝ) (k : ℝ) (ω : ℂ) (w : Fin 3 → ℂ)
    (x : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℂ :=
  ![Complex.I * w 1 * planeWavePhase ξ k ω x t, Complex.I * w 2 * planeWavePhase ξ k ω x t, 0]
theorem planeWaveTheta_def (ξ : Fin 3 → ℝ) (k : ℝ) (ω : ℂ) (w : Fin 3 → ℂ) (x : Fin 3 → ℝ)
    (t : ℝ) : planeWaveTheta ξ k ω w x t = ![Complex.I * w 1 * planeWavePhase ξ k ω x t,
      Complex.I * w 2 * planeWavePhase ξ k ω x t, 0] := by rfl
@[simp, grind =] theorem planeWaveTheta_apply_zero (ξ : Fin 3 → ℝ) (k : ℝ) (ω : ℂ) (w : Fin 3 → ℂ)
    (x : Fin 3 → ℝ) (t : ℝ) :
    planeWaveTheta ξ k ω w x t 0 = Complex.I * w 1 * planeWavePhase ξ k ω x t := by rfl
@[simp, grind =] theorem planeWaveTheta_apply_one (ξ : Fin 3 → ℝ) (k : ℝ) (ω : ℂ) (w : Fin 3 → ℂ)
    (x : Fin 3 → ℝ) (t : ℝ) :
    planeWaveTheta ξ k ω w x t 1 = Complex.I * w 2 * planeWavePhase ξ k ω x t := by rfl
@[simp, grind =] theorem planeWaveTheta_apply_two (ξ : Fin 3 → ℝ) (k : ℝ) (ω : ℂ) (w : Fin 3 → ℂ)
    (x : Fin 3 → ℝ) (t : ℝ) : planeWaveTheta ξ k ω w x t 2 = 0 := by rfl

/-- Unnormalized planar antiplane acoustic matrix `Q₂^{\mathrm{rwr}}(ξ, k)` for any planar
direction `ξ = (ξ₀, ξ₁, 0)` (coinciding with `acousticMatrixQ2 M ξ k` when `ξ₀² + ξ₁² = 1`). -/
@[nolint defsWithUnderscore]
def acousticMatrixQ2Planar (M : CosseratMaterial) (ξ : Fin 3 → ℝ) (k : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![k ^ 2 * (ξ 0 ^ 2 + ξ 1 ^ 2) * (M.μ_e + M.μ_c),
      -2 * M.μ_c * k * ξ 1, 2 * M.μ_c * k * ξ 0], ![-2 * M.μ_c * k * ξ 1,
      M.μ_e * M.L_c ^ 2 * k ^ 2 * ((2 * M.α₁ + M.α₃) * ξ 0 ^ 2 + (M.α₁ + M.α₂) * ξ 1 ^ 2) +
        4 * M.μ_c, M.μ_e * M.L_c ^ 2 * k ^ 2 * (M.α₁ - M.α₂ + M.α₃) * ξ 0 * ξ 1],
      ![2 * M.μ_c * k * ξ 0, M.μ_e * M.L_c ^ 2 * k ^ 2 * (M.α₁ - M.α₂ + M.α₃) * ξ 0 * ξ 1,
      M.μ_e * M.L_c ^ 2 * k ^ 2 * ((M.α₁ + M.α₂) * ξ 0 ^ 2 + (2 * M.α₁ + M.α₃) * ξ 1 ^ 2) +
        4 * M.μ_c]]
theorem acousticMatrixQ2Planar_def (M : CosseratMaterial) (ξ : Fin 3 → ℝ) (k : ℝ) :
    acousticMatrixQ2Planar M ξ k = Matrix.of ![![k ^ 2 * (ξ 0 ^ 2 + ξ 1 ^ 2) * (M.μ_e + M.μ_c),
      -2 * M.μ_c * k * ξ 1, 2 * M.μ_c * k * ξ 0], ![-2 * M.μ_c * k * ξ 1,
      M.μ_e * M.L_c ^ 2 * k ^ 2 * ((2 * M.α₁ + M.α₃) * ξ 0 ^ 2 + (M.α₁ + M.α₂) * ξ 1 ^ 2) +
        4 * M.μ_c, M.μ_e * M.L_c ^ 2 * k ^ 2 * (M.α₁ - M.α₂ + M.α₃) * ξ 0 * ξ 1],
      ![2 * M.μ_c * k * ξ 0, M.μ_e * M.L_c ^ 2 * k ^ 2 * (M.α₁ - M.α₂ + M.α₃) * ξ 0 * ξ 1,
      M.μ_e * M.L_c ^ 2 * k ^ 2 * ((M.α₁ + M.α₂) * ξ 0 ^ 2 + (2 * M.α₁ + M.α₃) * ξ 1 ^ 2) +
        4 * M.μ_c]] := by rfl
@[simp, grind =] theorem acousticMatrixQ2Planar_apply_00 (M : CosseratMaterial) (ξ : Fin 3 → ℝ)
    (k : ℝ) : acousticMatrixQ2Planar M ξ k 0 0 =
      k ^ 2 * (ξ 0 ^ 2 + ξ 1 ^ 2) * (M.μ_e + M.μ_c) := by rfl
@[simp, grind =] theorem acousticMatrixQ2Planar_apply_01 (M : CosseratMaterial) (ξ : Fin 3 → ℝ)
    (k : ℝ) : acousticMatrixQ2Planar M ξ k 0 1 = -2 * M.μ_c * k * ξ 1 := by rfl
@[simp, grind =] theorem acousticMatrixQ2Planar_apply_02 (M : CosseratMaterial) (ξ : Fin 3 → ℝ)
    (k : ℝ) : acousticMatrixQ2Planar M ξ k 0 2 = 2 * M.μ_c * k * ξ 0 := by rfl
@[simp, grind =] theorem acousticMatrixQ2Planar_apply_10 (M : CosseratMaterial) (ξ : Fin 3 → ℝ)
    (k : ℝ) : acousticMatrixQ2Planar M ξ k 1 0 = -2 * M.μ_c * k * ξ 1 := by rfl
@[simp, grind =] theorem acousticMatrixQ2Planar_apply_11 (M : CosseratMaterial) (ξ : Fin 3 → ℝ)
    (k : ℝ) : acousticMatrixQ2Planar M ξ k 1 1 = M.μ_e * M.L_c ^ 2 * k ^ 2 *
      ((2 * M.α₁ + M.α₃) * ξ 0 ^ 2 + (M.α₁ + M.α₂) * ξ 1 ^ 2) + 4 * M.μ_c := by rfl
@[simp, grind =] theorem acousticMatrixQ2Planar_apply_12 (M : CosseratMaterial) (ξ : Fin 3 → ℝ)
    (k : ℝ) : acousticMatrixQ2Planar M ξ k 1 2 =
      M.μ_e * M.L_c ^ 2 * k ^ 2 * (M.α₁ - M.α₂ + M.α₃) * ξ 0 * ξ 1 := by rfl
@[simp, grind =] theorem acousticMatrixQ2Planar_apply_20 (M : CosseratMaterial) (ξ : Fin 3 → ℝ)
    (k : ℝ) : acousticMatrixQ2Planar M ξ k 2 0 = 2 * M.μ_c * k * ξ 0 := by rfl
@[simp, grind =] theorem acousticMatrixQ2Planar_apply_21 (M : CosseratMaterial) (ξ : Fin 3 → ℝ)
    (k : ℝ) : acousticMatrixQ2Planar M ξ k 2 1 =
      M.μ_e * M.L_c ^ 2 * k ^ 2 * (M.α₁ - M.α₂ + M.α₃) * ξ 0 * ξ 1 := by rfl
@[simp, grind =] theorem acousticMatrixQ2Planar_apply_22 (M : CosseratMaterial) (ξ : Fin 3 → ℝ)
    (k : ℝ) : acousticMatrixQ2Planar M ξ k 2 2 = M.μ_e * M.L_c ^ 2 * k ^ 2 *
      ((M.α₁ + M.α₂) * ξ 0 ^ 2 + (2 * M.α₁ + M.α₃) * ξ 1 ^ 2) + 4 * M.μ_c := by rfl
theorem isSymm_acousticMatrixQ2Planar (M : CosseratMaterial) (ξ : Fin 3 → ℝ) (k : ℝ) :
    (acousticMatrixQ2Planar M ξ k).IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp
theorem acousticMatrixQ2Planar_eq_acousticMatrixQ2 (M : CosseratMaterial) {ξ : Fin 3 → ℝ}
    (hξ : ξ 0 ^ 2 + ξ 1 ^ 2 = 1) (k : ℝ) :
    acousticMatrixQ2Planar M ξ k = acousticMatrixQ2 M ξ k := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hξ]
private lemma forall_fin3_iff {P : Fin 3 → Prop} : (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

/-- Algebraic reduction (Eqs. (2.8), (4.19)): for `ξ = (ξ₀, ξ₁, 0)`, the plane-wave
ansatz (Eq. (2.7)) solves the complexified Cosserat PDE on `ℝ³` if and only if
`Q₂^{\mathrm{rwr}}(ξ, k) w = ω² Î w`. -/
theorem satisfiesComplexCosseratPDE_planeWave_iff (M : CosseratMaterial) {ξ : Fin 3 → ℝ}
    (hξ₂ : ξ 2 = 0) (k : ℝ) (ω : ℂ) (w : Fin 3 → ℂ) :
    SatisfiesComplexCosseratPDE M (planeWaveU ξ k ω w) (planeWaveTheta ξ k ω w) Set.univ ↔
      (acousticMatrixQ2Planar M ξ k).map (algebraMap ℝ ℂ) *ᵥ w =
        (ω ^ 2) • ((inertiaMatrixHat M).map (algebraMap ℝ ℂ) *ᵥ w) := by
  rw [satisfiesComplexCosseratPDE_iff, inertiaMatrixHat_def]
  refine (show ∀ (P : (Fin 3 → ℝ) → ℝ → Prop) (Q : Prop),
      (∀ x t, P x t ↔ Q) → ((∀ x ∈ Set.univ, ∀ t, P x t) ↔ Q) from
    fun P Q h ↦ ⟨fun H ↦ (h 0 0).mp (H 0 trivial 0), fun hQ x _ t ↦ (h x t).mpr hQ⟩) _ _
    fun x t ↦ ?_
  have hdx0 (l : Fin 3) : partialDerivComplex l (fun _ : Fin 3 → ℝ ↦ (0 : ℂ)) = fun _ ↦ 0 :=
    funext fun y ↦ by simp [partialDerivComplex_apply]
  have hII (a b c : ℂ) : Complex.I * a * (Complex.I * b * c) = -(a * b * c) := by
    linear_combination a * b * c * Complex.I_sq
  have hph : planeWavePhase ξ k ω x t ≠ 0 := planeWavePhase_ne_zero ξ k ω x t
  rw [forall_fin3_iff, funext_iff, forall_fin3_iff]
  simp only [Fin.isValue, Fin.sum_univ_three, planeWaveU_apply_zero, planeWaveU_apply_one,
    planeWaveU_apply_two, planeWaveTheta_apply_zero, planeWaveTheta_apply_one,
    planeWaveTheta_apply_two, deriv_deriv_const_planeWavePhase,
    partialDerivComplex₂_const_planeWavePhase, partialDerivComplex_const_planeWavePhase, hdx0,
    hξ₂, Complex.ofReal_zero, deriv_const', mul_zero, zero_mul, add_zero, zero_add, sub_zero,
    Matrix.leviCivita3_012, Matrix.leviCivita3_021, Matrix.leviCivita3_120,
    Matrix.leviCivita3_102, Matrix.leviCivita3_201, Matrix.leviCivita3_210,
    Matrix.leviCivita3_self_left, Matrix.leviCivita3_self_right, Matrix.leviCivita3_self_outer,
    Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
    acousticMatrixQ2Planar_apply_00, acousticMatrixQ2Planar_apply_01,
    acousticMatrixQ2Planar_apply_02, acousticMatrixQ2Planar_apply_10,
    acousticMatrixQ2Planar_apply_11, acousticMatrixQ2Planar_apply_12,
    acousticMatrixQ2Planar_apply_20, acousticMatrixQ2Planar_apply_21,
    acousticMatrixQ2Planar_apply_22, Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, neg_zero, hII,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat, true_and, and_true]
  refine ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨mul_right_cancel₀ hph (by linear_combination h2),
      mul_left_cancel₀ Complex.I_ne_zero (mul_right_cancel₀ hph (by linear_combination h0)),
      mul_left_cancel₀ Complex.I_ne_zero (mul_right_cancel₀ hph (by linear_combination h1))⟩,
    fun ⟨r0, r1, r2⟩ ↦ ⟨by linear_combination Complex.I * planeWavePhase ξ k ω x t * r1,
      by linear_combination Complex.I * planeWavePhase ξ k ω x t * r2,
      by linear_combination planeWavePhase ξ k ω x t * r0⟩⟩

/-! ### Section 2.2 (line 245): Planar Rotational Isotropy -/

/-- Euclidean planar norm `√(ξ₀² + ξ₁²)` of a direction vector `ξ : Fin 3 → ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def planarDirNorm (ξ : Fin 3 → ℝ) : ℝ := Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)
theorem planarDirNorm_def (ξ : Fin 3 → ℝ) :
    planarDirNorm ξ = Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2) := by rfl
theorem planarDirNorm_pos_of_ne {ξ : Fin 3 → ℝ} (hξ₂ : ξ 2 = 0) (hξ : ξ ≠ 0) :
    0 < planarDirNorm ξ := by
  rw [planarDirNorm_def, Real.sqrt_pos]; by_contra hle; push Not at hle
  have h0 : ξ 0 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
  have h1 : ξ 1 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
  exact hξ (by ext i; fin_cases i <;> simp [h0, h1, hξ₂])

/-- Orthogonal `SO(3)` rotation aligning `(ξ₀, ξ₁)` with `(1, 0)` in the `(ϑ₁, ϑ₂)` plane. -/
@[nolint defsWithUnderscore]
noncomputable def planarRotationMatrix (ξ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let r := planarDirNorm ξ
  Matrix.of ![![1, 0, 0], ![0, ξ 0 / r, -ξ 1 / r], ![0, ξ 1 / r, ξ 0 / r]]
theorem planarRotationMatrix_def (ξ : Fin 3 → ℝ) :
    planarRotationMatrix ξ = Matrix.of ![![1, 0, 0],
      ![0, ξ 0 / planarDirNorm ξ, -ξ 1 / planarDirNorm ξ],
      ![0, ξ 1 / planarDirNorm ξ, ξ 0 / planarDirNorm ξ]] := by rfl
private lemma planarRotationMatrix_unit_sq {ξ : Fin 3 → ℝ} (hξ₂ : ξ 2 = 0) (hξ : ξ ≠ 0) :
    (ξ 0 / planarDirNorm ξ) ^ 2 + (ξ 1 / planarDirNorm ξ) ^ 2 = 1 := by
  have hr : planarDirNorm ξ ≠ 0 := (planarDirNorm_pos_of_ne hξ₂ hξ).ne'
  have hsq : planarDirNorm ξ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := Real.sq_sqrt (by positivity)
  field_simp [hr]; linarith
theorem planarRotationMatrix_transpose_mul_self {ξ : Fin 3 → ℝ} (hξ₂ : ξ 2 = 0) (hξ : ξ ≠ 0) :
    (planarRotationMatrix ξ)ᵀ * planarRotationMatrix ξ = 1 := by
  have hcs := planarRotationMatrix_unit_sq hξ₂ hξ; ring_nf at hcs
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [planarRotationMatrix_def, Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf <;> linarith
theorem planarRotationMatrix_mul_transpose {ξ : Fin 3 → ℝ} (hξ₂ : ξ 2 = 0) (hξ : ξ ≠ 0) :
    planarRotationMatrix ξ * (planarRotationMatrix ξ)ᵀ = 1 := by
  have hcs := planarRotationMatrix_unit_sq hξ₂ hξ; ring_nf at hcs
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [planarRotationMatrix_def, Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf <;> linarith
theorem planarRotationMatrix_det {ξ : Fin 3 → ℝ} (hξ₂ : ξ 2 = 0) (hξ : ξ ≠ 0) :
    (planarRotationMatrix ξ).det = 1 := by
  simp only [planarRotationMatrix_def, Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination planarRotationMatrix_unit_sq hξ₂ hξ
theorem planarRotationMatrix_comm_inertiaMatrixHat (M : CosseratMaterial)
    {ξ : Fin 3 → ℝ} (hξ₂ : ξ 2 = 0) (hξ : ξ ≠ 0) :
    (planarRotationMatrix ξ)ᵀ * inertiaMatrixHat M * planarRotationMatrix ξ =
      inertiaMatrixHat M := by
  have hcs := planarRotationMatrix_unit_sq hξ₂ hξ; ring_nf at hcs
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [planarRotationMatrix_def, Matrix.mul_apply, Fin.sum_univ_three,
      inertiaMatrixHat_apply_of_ne] <;>
    ring_nf <;> linear_combination (M.ρ * M.j * M.μ_e * M.τ_c ^ 2) * hcs

/-- Planar rotational isotropy: `Q₂^{\mathrm{rwr}}(ξ, k)` is orthogonally congruent to
`Q₂(e₁, k √(ξ₀² + ξ₁²))` for every nonzero planar direction `ξ = (ξ₀, ξ₁, 0)`. -/
theorem planarRotationMatrix_congr_acousticMatrixQ2Planar (M : CosseratMaterial)
    {ξ : Fin 3 → ℝ} (hξ₂ : ξ 2 = 0) (hξ : ξ ≠ 0) (k : ℝ) :
    (planarRotationMatrix ξ)ᵀ * acousticMatrixQ2Planar M ξ k * planarRotationMatrix ξ =
      acousticMatrixQ2 M ![1, 0, 0] (k * planarDirNorm ξ) := by
  have hr : planarDirNorm ξ ≠ 0 := (planarDirNorm_pos_of_ne hξ₂ hξ).ne'
  have hsq : planarDirNorm ξ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := Real.sq_sqrt (by positivity)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, planarRotationMatrix_def,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      acousticMatrixQ2Planar_apply_00, acousticMatrixQ2Planar_apply_01,
      acousticMatrixQ2Planar_apply_02, acousticMatrixQ2Planar_apply_10,
      acousticMatrixQ2Planar_apply_11, acousticMatrixQ2Planar_apply_12,
      acousticMatrixQ2Planar_apply_20, acousticMatrixQ2Planar_apply_21,
      acousticMatrixQ2Planar_apply_22, acousticMatrixQ2_apply_00, acousticMatrixQ2_apply_01,
      acousticMatrixQ2_apply_02, acousticMatrixQ2_apply_10, acousticMatrixQ2_apply_11,
      acousticMatrixQ2_apply_12, acousticMatrixQ2_apply_20, acousticMatrixQ2_apply_21,
      acousticMatrixQ2_apply_22] <;>
    (field_simp [hr]; (repeat rw [hsq]); ring)

/-! ### Section 2.2: Proposition 2.1, Repaired Iff & Counterexample -/

/-- Property that for every `k > 0`, plane waves in direction `ξ` exist and have strictly positive
real squared frequency `ω² > 0`. -/
@[nolint defsWithUnderscore]
def AdmitsOnlyRealPositivePlaneWaves (M : CosseratMaterial) (ξ : Fin 3 → ℝ) : Prop :=
  ∀ k : ℝ, 0 < k → (∃ ω : ℂ, ∃ w : Fin 3 → ℂ, w ≠ 0 ∧
      SatisfiesComplexCosseratPDE M (planeWaveU ξ k ω w) (planeWaveTheta ξ k ω w) Set.univ) ∧
    ∀ ω : ℂ, ∀ w : Fin 3 → ℂ, w ≠ 0 →
      SatisfiesComplexCosseratPDE M (planeWaveU ξ k ω w) (planeWaveTheta ξ k ω w) Set.univ →
      (ω ^ 2).im = 0 ∧ 0 < (ω ^ 2).re
theorem admitsOnlyRealPositivePlaneWaves_def (M : CosseratMaterial) (ξ : Fin 3 → ℝ) :
    AdmitsOnlyRealPositivePlaneWaves M ξ = ∀ k : ℝ, 0 < k → (∃ ω : ℂ, ∃ w : Fin 3 → ℂ, w ≠ 0 ∧
        SatisfiesComplexCosseratPDE M (planeWaveU ξ k ω w) (planeWaveTheta ξ k ω w) Set.univ) ∧
      ∀ ω : ℂ, ∀ w : Fin 3 → ℂ, w ≠ 0 →
        SatisfiesComplexCosseratPDE M (planeWaveU ξ k ω w) (planeWaveTheta ξ k ω w) Set.univ →
        (ω ^ 2).im = 0 ∧ 0 < (ω ^ 2).re := by rfl
@[simp, grind =] theorem admitsOnlyRealPositivePlaneWaves_iff (M : CosseratMaterial)
    (ξ : Fin 3 → ℝ) : AdmitsOnlyRealPositivePlaneWaves M ξ ↔
      ∀ k : ℝ, 0 < k → (∃ ω : ℂ, ∃ w : Fin 3 → ℂ, w ≠ 0 ∧
        SatisfiesComplexCosseratPDE M (planeWaveU ξ k ω w) (planeWaveTheta ξ k ω w) Set.univ) ∧
      ∀ ω : ℂ, ∀ w : Fin 3 → ℂ, w ≠ 0 →
        SatisfiesComplexCosseratPDE M (planeWaveU ξ k ω w) (planeWaveTheta ξ k ω w) Set.univ →
        (ω ^ 2).im = 0 ∧ 0 < (ω ^ 2).re := by rfl
private lemma complex_sq_root_exists (z : ℂ) : ∃ ω : ℂ, ω ^ 2 = z := by
  let r : ℝ := ‖z‖; let a : ℝ := Real.sqrt ((r + z.re) / 2)
  let b : ℝ := if 0 ≤ z.im then Real.sqrt ((r - z.re) / 2) else -Real.sqrt ((r - z.re) / 2)
  refine ⟨⟨a, b⟩, ?_⟩; have hre_le : |z.re| ≤ r := Complex.abs_re_le_norm z
  have ha : a ^ 2 = (r + z.re) / 2 := Real.sq_sqrt (by linarith [(abs_le.mp hre_le).1])
  have hb : b ^ 2 = (r - z.re) / 2 := by
    dsimp [b]; split_ifs <;> [skip; rw [neg_sq]] <;>
      exact Real.sq_sqrt (by linarith [(abs_le.mp hre_le).2])
  have hr2 : r ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    dsimp [r]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hab_sq : (a * b) ^ 2 = (z.im / 2) ^ 2 := by
    rw [mul_pow, ha, hb]; linear_combination (1 / 4 : ℝ) * hr2
  have hab : a * b = z.im / 2 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hab_sq with h | h; · exact h
    have ha_nn : 0 ≤ a := Real.sqrt_nonneg _; by_cases him : 0 ≤ z.im
    · have hb_nn : 0 ≤ b := by simp only [b, him, ↓reduceIte]; exact Real.sqrt_nonneg _
      linarith [mul_nonneg ha_nn hb_nn]
    · have hb_np : b ≤ 0 := by
        simp only [b, him, ↓reduceIte]; exact neg_nonpos.mpr (Real.sqrt_nonneg _)
      linarith [mul_nonpos_of_nonneg_of_nonpos ha_nn hb_np]
  apply Complex.ext <;> [simp only [sq, Complex.mul_re]; simp only [sq, Complex.mul_im]] <;>
    linarith
private lemma exists_sq_mul_add_pos {A C : ℝ} (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ 0 < K ^ 2 * A + C := by
  let M : ℝ := |A| + 1; have hM : 0 < M := by positivity
  refine ⟨Real.sqrt (C / (2 * M)), Real.sqrt_pos.mpr (div_pos hC (by positivity)), ?_⟩
  have hK2 : Real.sqrt (C / (2 * M)) ^ 2 = C / (2 * M) :=
    Real.sq_sqrt (div_nonneg hC.le (by positivity))
  have hmul : -(C / 2) ≤ (C / (2 * M)) * A :=
    calc -(C / 2) = (C / (2 * M)) * (-M) := by field_simp [hM.ne']
      _ ≤ (C / (2 * M)) * A := mul_le_mul_of_nonneg_left (by linarith [neg_abs_le A])
          (div_nonneg hC.le (by positivity))
  rw [hK2]; linarith
private lemma exists_sq_mul_add_neg {B C : ℝ} (hB : B < 0) :
    ∃ K : ℝ, 0 < K ∧ K ^ 2 * B + C < 0 := by
  let M : ℝ := |C| + 1; have hBn : 0 < -B := neg_pos.mpr hB; have hM : 0 < M := by positivity
  refine ⟨Real.sqrt (M / (-B)), Real.sqrt_pos.mpr (div_pos hM hBn), ?_⟩
  have hK2 : Real.sqrt (M / (-B)) ^ 2 = M / (-B) := Real.sq_sqrt (div_nonneg hM.le hBn.le)
  have hmul : (M / (-B)) * B = -M := by have hBne : B ≠ 0 := hB.ne; field_simp [hBne]
  rw [hK2, hmul]; linarith [le_abs_self C]
private lemma single_ne_zero (i : Fin 3) : (Pi.single (M := fun _ : Fin 3 ↦ ℂ) i 1) ≠ 0 :=
  fun h0 ↦ by have := congrFun h0 i; simp at this
private lemma map_transpose_ofReal (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (A.map (algebraMap ℝ ℂ))ᵀ = Aᵀ.map (algebraMap ℝ ℂ) := rfl
private lemma map_one_ofReal : (1 : Matrix (Fin 3) (Fin 3) ℝ).map (algebraMap ℝ ℂ) = 1 :=
  Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)
private lemma quad_form_e1_pos_of_coeffs {M : CosseratMaterial} {K : ℝ}
    (hd0 : 0 < K ^ 2 * (M.μ_e + M.μ_c))
    (hd1 : 0 < M.μ_e * M.L_c ^ 2 * K ^ 2 * (2 * M.α₁ + M.α₃) + 4 * M.μ_c)
    (hdet : 0 < (K ^ 2 * (M.μ_e + M.μ_c)) *
      (M.μ_e * M.L_c ^ 2 * K ^ 2 * (M.α₁ + M.α₂) + 4 * M.μ_c) - (2 * M.μ_c * K) ^ 2)
    {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    0 < star x ⬝ᵥ (acousticMatrixQ2 M ![1, 0, 0] K *ᵥ x) := by
  let a := K ^ 2 * (M.μ_e + M.μ_c); let b := 2 * M.μ_c * K
  let d1 := M.μ_e * M.L_c ^ 2 * K ^ 2 * (2 * M.α₁ + M.α₃) + 4 * M.μ_c
  let d2 := M.μ_e * M.L_c ^ 2 * K ^ 2 * (M.α₁ + M.α₂) + 4 * M.μ_c
  have hmul_a : a * (star x ⬝ᵥ (acousticMatrixQ2 M ![1, 0, 0] K *ᵥ x)) =
      a * (d1 * x 1 ^ 2) + (a * x 0 + b * x 2) ^ 2 + (a * d2 - b ^ 2) * x 2 ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue,
      acousticMatrixQ2_apply_00, acousticMatrixQ2_apply_01, acousticMatrixQ2_apply_02,
      acousticMatrixQ2_apply_10, acousticMatrixQ2_apply_11, acousticMatrixQ2_apply_12,
      acousticMatrixQ2_apply_20, acousticMatrixQ2_apply_21, acousticMatrixQ2_apply_22,
      Matrix.cons_val_zero, Matrix.cons_val_one]; dsimp [a, b, d1, d2]; ring
  refine pos_of_mul_pos_right ?_ hd0.le; rw [hmul_a]
  have ht1 : 0 ≤ a * (d1 * x 1 ^ 2) := mul_nonneg hd0.le (mul_nonneg hd1.le (sq_nonneg _))
  have ht2 : 0 ≤ (a * x 0 + b * x 2) ^ 2 := sq_nonneg _
  have ht3 : 0 ≤ (a * d2 - b ^ 2) * x 2 ^ 2 := mul_nonneg hdet.le (sq_nonneg _)
  by_cases hx2 : x 2 ≠ 0; · linarith [mul_pos hdet (sq_pos_of_ne_zero hx2)]
  push Not at hx2; by_cases hx1 : x 1 ≠ 0
  · linarith [mul_pos hd0 (mul_pos hd1 (sq_pos_of_ne_zero hx1))]
  · push Not at hx1
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> simp [h0, hx1, hx2])
    have : 0 < (a * x 0 + b * x 2) ^ 2 := by
      rw [hx2, mul_zero, add_zero]; exact sq_pos_of_ne_zero (mul_ne_zero hd0.ne' hx0)
    linarith

/-- Positive definiteness of `Q₂(ξ, k)` for any planar unit direction `ξ = (ξ₀, ξ₁, 0)` and
`k > 0` under Eq. (2.11) and `HasPositiveInertia`. -/
theorem posDef_acousticMatrixQ2_of_waveConditions {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hW : M.HasWaveConditions)
    {ξ : Fin 3 → ℝ} (hξ₂ : ξ 2 = 0) (hξ : ξ 0 ^ 2 + ξ 1 ^ 2 = 1)
    {k : ℝ} (hk : 0 < k) : (acousticMatrixQ2 M ξ k).PosDef := by
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ by simp [h0] at hξ
  have hr : planarDirNorm ξ = 1 := by rw [planarDirNorm_def, hξ, Real.sqrt_one]
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨isSymm_acousticMatrixQ2 M ξ k, fun x hx ↦ ?_⟩
  rw [CosseratMaterial.hasPositiveInertia_iff] at hI; rcases hI with ⟨_, _, hLc, _⟩
  rw [CosseratMaterial.hasWaveConditions_iff] at hW; rcases hW with ⟨hμe, hμc, hα12, hα13⟩
  have hcongr := planarRotationMatrix_congr_acousticMatrixQ2Planar M hξ₂ hξ_ne k
  rw [acousticMatrixQ2Planar_eq_acousticMatrixQ2 M hξ k, hr, mul_one] at hcongr
  set R := planarRotationMatrix ξ; have hR_orth := planarRotationMatrix_mul_transpose hξ₂ hξ_ne
  have hQ_eq : acousticMatrixQ2 M ξ k = R * acousticMatrixQ2 M ![1, 0, 0] k * Rᵀ := by
    calc acousticMatrixQ2 M ξ k = (R * Rᵀ) * acousticMatrixQ2 M ξ k * (R * Rᵀ) := by
            rw [hR_orth]; simp
      _ = R * (Rᵀ * acousticMatrixQ2 M ξ k * R) * Rᵀ := by simp [Matrix.mul_assoc]
      _ = R * acousticMatrixQ2 M ![1, 0, 0] k * Rᵀ := by rw [hcongr]
  have hy_ne : Rᵀ *ᵥ x ≠ 0 := fun hy0 ↦ hx (by
    rw [← Matrix.one_mulVec x, ← hR_orth, ← Matrix.mulVec_mulVec, hy0, Matrix.mulVec_zero])
  rw [show star x ⬝ᵥ (acousticMatrixQ2 M ξ k *ᵥ x) =
      star (Rᵀ *ᵥ x) ⬝ᵥ (acousticMatrixQ2 M ![1, 0, 0] k *ᵥ (Rᵀ *ᵥ x)) by
    rw [hQ_eq, star_trivial, star_trivial, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]]
  refine quad_form_e1_pos_of_coeffs (by positivity) (by positivity) ?_ hy_ne
  rw [show (k ^ 2 * (M.μ_e + M.μ_c)) *
      (M.μ_e * M.L_c ^ 2 * k ^ 2 * (M.α₁ + M.α₂) + 4 * M.μ_c) - (2 * M.μ_c * k) ^ 2 =
      k ^ 2 * (k ^ 2 * M.μ_e * M.L_c ^ 2 * (M.μ_e + M.μ_c) * (M.α₁ + M.α₂) +
        4 * M.μ_e * M.μ_c) by ring]; positivity

/-- Positive definiteness of the inertia-normalized acoustic matrix `Q̃₂(ξ, k)` for any planar
unit direction `ξ = (ξ₀, ξ₁, 0)` and `k > 0` under Eq. (2.11) and `HasPositiveInertia`. -/
theorem posDef_acousticMatrixTildeQ2_of_waveConditions {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hW : M.HasWaveConditions)
    {ξ : Fin 3 → ℝ} (hξ₂ : ξ 2 = 0) (hξ : ξ 0 ^ 2 + ξ 1 ^ 2 = 1)
    {k : ℝ} (hk : 0 < k) : (acousticMatrixTildeQ2 M ξ k).PosDef := by
  have hQ := posDef_acousticMatrixQ2_of_waveConditions hI hW hξ₂ hξ hk
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hQ ⊢
  refine ⟨isSymm_acousticMatrixTildeQ2 M ξ k, fun x hx ↦ ?_⟩
  rw [CosseratMaterial.hasPositiveInertia_iff] at hI; rcases hI with ⟨hρ, hj, _, hτ⟩
  rw [CosseratMaterial.hasWaveConditions_iff] at hW; have hμe := hW.1
  have hρs : (√M.ρ)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hρ).ne'
  have hJs : (√(M.ρ * M.j * M.μ_e * M.τ_c ^ 2))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  have hy_ne : inertiaInvSqrtMatrix M *ᵥ x ≠ 0 := fun hy0 ↦ hx (by
    ext i; have hi := congrFun hy0 i; fin_cases i <;> simpa [Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, inertiaInvSqrtMatrix_apply_of_ne, hρs, hJs] using hi)
  rw [show star x ⬝ᵥ (acousticMatrixTildeQ2 M ξ k *ᵥ x) =
      star (inertiaInvSqrtMatrix M *ᵥ x) ⬝ᵥ
        (acousticMatrixQ2 M ξ k *ᵥ (inertiaInvSqrtMatrix M *ᵥ x)) by
    rw [acousticMatrixTildeQ2_def, star_trivial, star_trivial, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (isSymm_inertiaInvSqrtMatrix M).eq]]; exact hQ.2 hy_ne

private lemma real_symm_generalized_eigenvalue_pos {Q I : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ_symm : Q.IsSymm) (hI_symm : I.IsSymm)
    (hQ_pos : ∀ x : Fin 3 → ℝ, x ≠ 0 → 0 < star x ⬝ᵥ (Q *ᵥ x))
    (hI_pos : ∀ x : Fin 3 → ℝ, x ≠ 0 → 0 < star x ⬝ᵥ (I *ᵥ x))
    {ω : ℂ} {w : Fin 3 → ℂ} (hw : w ≠ 0)
    (heig : Q.map (algebraMap ℝ ℂ) *ᵥ w = (ω ^ 2) • (I.map (algebraMap ℝ ℂ) *ᵥ w)) :
    (ω ^ 2).im = 0 ∧ 0 < (ω ^ 2).re := by
  let u : Fin 3 → ℝ := fun i ↦ (w i).re; let v : Fin 3 → ℝ := fun i ↦ (w i).im
  have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra hboth; push Not at hboth
    exact hw (funext fun i ↦ Complex.ext (congrFun hboth.1 i) (congrFun hboth.2 i))
  have hform (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsSymm) :
      star w ⬝ᵥ (A.map (algebraMap ℝ ℂ) *ᵥ w) =
        ((star u ⬝ᵥ (A *ᵥ u) + star v ⬝ᵥ (A *ᵥ v) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp only [Pi.star_apply, Complex.star_def, dotProduct, Matrix.mulVec,
      Matrix.map_apply, Complex.coe_algebraMap, Fin.sum_univ_three, Fin.isValue, Complex.add_re,
      Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, star_trivial, u, v]
    · ring
    · linear_combination (w 0).im * (w 1).re * hA.apply 0 1 + (w 0).im * (w 2).re * hA.apply 0 2 +
        (w 1).im * (w 2).re * hA.apply 1 2 - (w 0).re * (w 1).im * hA.apply 0 1 -
        (w 0).re * (w 2).im * hA.apply 0 2 - (w 1).re * (w 2).im * hA.apply 1 2
  have hnn {A : Matrix (Fin 3) (Fin 3) ℝ}
      (hA_pos : ∀ x : Fin 3 → ℝ, x ≠ 0 → 0 < star x ⬝ᵥ (A *ᵥ x)) (y : Fin 3 → ℝ) :
      0 ≤ star y ⬝ᵥ (A *ᵥ y) := by
    by_cases hy0 : y = 0; · simp [hy0]
    · exact (hA_pos y hy0).le
  have hq {A : Matrix (Fin 3) (Fin 3) ℝ}
      (hA_pos : ∀ x : Fin 3 → ℝ, x ≠ 0 → 0 < star x ⬝ᵥ (A *ᵥ x)) :
      0 < star u ⬝ᵥ (A *ᵥ u) + star v ⬝ᵥ (A *ᵥ v) := by
    rcases huv_ne with hu | hv
    · linarith [hA_pos u hu, hnn hA_pos v]
    · linarith [hA_pos v hv, hnn hA_pos u]
  have hqQ := hq hQ_pos; have hqI := hq hI_pos
  have hdot := congrArg (fun z : Fin 3 → ℂ ↦ star w ⬝ᵥ z) heig
  rw [dotProduct_smul, smul_eq_mul, hform Q hQ_symm, hform I hI_symm] at hdot
  have hω_eq : ω ^ 2 = (((star u ⬝ᵥ (Q *ᵥ u) + star v ⬝ᵥ (Q *ᵥ v)) /
      (star u ⬝ᵥ (I *ᵥ u) + star v ⬝ᵥ (I *ᵥ v)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_div]; exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr hqI.ne') hdot.symm
  rw [hω_eq]; exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact div_pos hqQ hqI⟩
private lemma e1_basis_mode_eig {M : CosseratMaterial} {K c : ℝ} {ω : ℂ} (i : Fin 3)
    (hoff : ∀ j : Fin 3, j ≠ i → acousticMatrixQ2 M ![1, 0, 0] K j i = 0)
    (hdiag : acousticMatrixQ2 M ![1, 0, 0] K i i = c * inertiaMatrixHat M i i)
    (hω : ω ^ 2 = (c : ℂ)) :
    (acousticMatrixQ2 M ![1, 0, 0] K).map (algebraMap ℝ ℂ) *ᵥ
        Pi.single (M := fun _ : Fin 3 ↦ ℂ) i 1 =
      (ω ^ 2) • ((inertiaMatrixHat M).map (algebraMap ℝ ℂ) *ᵥ
        Pi.single (M := fun _ : Fin 3 ↦ ℂ) i 1) := by
  ext j; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, hω]
  by_cases hji : j = i
  · subst hji; rw [hdiag]; push_cast; ring
  · rw [hoff j hji, inertiaMatrixHat_apply_of_ne M hji]; simp
private lemma exists_e1_mode_of_pos_inertia {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hμe : 0 < M.μ_e) (K : ℝ) :
    ∃ ω : ℂ, ∃ w : Fin 3 → ℂ, w ≠ 0 ∧
      (acousticMatrixQ2 M ![1, 0, 0] K).map (algebraMap ℝ ℂ) *ᵥ w =
        (ω ^ 2) • ((inertiaMatrixHat M).map (algebraMap ℝ ℂ) *ᵥ w) := by
  rw [CosseratMaterial.hasPositiveInertia_iff] at hI; rcases hI with ⟨hρ, hj, _, hτ⟩
  have hJ : 0 < M.ρ * M.j * M.μ_e * M.τ_c ^ 2 := by positivity
  by_cases hμc : M.μ_c = 0
  · obtain ⟨ω, hω⟩ := complex_sq_root_exists (((K ^ 2 * M.μ_e) / M.ρ : ℝ) : ℂ)
    exact ⟨ω, Pi.single (M := fun _ : Fin 3 ↦ ℂ) 0 1, single_ne_zero 0, e1_basis_mode_eig 0
      (fun j hj ↦ by fin_cases j <;> simp at hj ⊢; simp [hμc])
      (by simp [hμc, div_mul_cancel₀ _ hρ.ne']) hω⟩
  · obtain ⟨ω, hω⟩ := complex_sq_root_exists
      (((M.μ_e * M.L_c ^ 2 * K ^ 2 * (2 * M.α₁ + M.α₃) + 4 * M.μ_c) /
        (M.ρ * M.j * M.μ_e * M.τ_c ^ 2) : ℝ) : ℂ)
    exact ⟨ω, Pi.single (M := fun _ : Fin 3 ↦ ℂ) 1 1, single_ne_zero 1, e1_basis_mode_eig 1
      (fun j hj ↦ by fin_cases j <;> simp at hj ⊢) (by simp [div_mul_cancel₀ _ hJ.ne']) hω⟩
private lemma coupled_block_det_pos_of_e1_modes {M : CosseratMaterial}
    (hρ : M.ρ ≠ 0) (hJ : M.ρ * M.j * M.μ_e * M.τ_c ^ 2 ≠ 0) (hμc : M.μ_c ≠ 0) (K : ℝ) (hK : K ≠ 0)
    (huniv : ∀ ω : ℂ, ∀ w : Fin 3 → ℂ, w ≠ 0 →
      (acousticMatrixQ2 M ![1, 0, 0] K).map (algebraMap ℝ ℂ) *ᵥ w =
        (ω ^ 2) • ((inertiaMatrixHat M).map (algebraMap ℝ ℂ) *ᵥ w) →
      (ω ^ 2).im = 0 ∧ 0 < (ω ^ 2).re) :
    0 < K ^ 2 * (K ^ 2 * M.μ_e * M.L_c ^ 2 * (M.μ_e + M.μ_c) * (M.α₁ + M.α₂) +
      4 * M.μ_e * M.μ_c) / (M.ρ * (M.ρ * M.j * M.μ_e * M.τ_c ^ 2)) := by
  let a : ℝ := K ^ 2 * (M.μ_e + M.μ_c) / M.ρ; let b : ℝ := 2 * M.μ_c * K / M.ρ
  let c : ℝ := 2 * M.μ_c * K / (M.ρ * M.j * M.μ_e * M.τ_c ^ 2)
  let d : ℝ := (M.μ_e * M.L_c ^ 2 * K ^ 2 * (M.α₁ + M.α₂) + 4 * M.μ_c) /
    (M.ρ * M.j * M.μ_e * M.τ_c ^ 2)
  let disc : ℂ := (((a - d) ^ 2 + 4 * b * c : ℝ) : ℂ)
  obtain ⟨δ, hδ⟩ := complex_sq_root_exists disc
  let z1 : ℂ := ((a + d : ℝ) : ℂ) / 2 + δ / 2; let z2 : ℂ := ((a + d : ℝ) : ℂ) / 2 - δ / 2
  have hz_pos (z : ℂ) (hz : z = z1 ∨ z = z2) : z.im = 0 ∧ 0 < z.re := by
    have hq : z ^ 2 - ((a : ℂ) + (d : ℂ)) * z + ((a : ℂ) * (d : ℂ) - (b : ℂ) * (c : ℂ)) = 0 := by
      have hfac : z ^ 2 - ((a : ℂ) + (d : ℂ)) * z + ((a : ℂ) * (d : ℂ) - (b : ℂ) * (c : ℂ)) =
          (z - z1) * (z - z2) := by
        dsimp [z1, z2, disc] at hδ ⊢; push_cast at hδ ⊢; linear_combination (1 / 4 : ℂ) * hδ
      rw [hfac]; rcases hz with rfl | rfl <;> simp
    obtain ⟨ω, hω⟩ := complex_sq_root_exists z; rw [← hω]
    let w : Fin 3 → ℂ := ![((d : ℂ) - z), 0, -(c : ℂ)]
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hμc) hK) hJ)
    refine huniv ω w (fun h0 ↦ by have := congrFun h0 2; simp [w, hc_ne] at this) ?_
    have ha_eq : (K : ℂ) ^ 2 * ((M.μ_e : ℂ) + (M.μ_c : ℂ)) = (a : ℂ) * (M.ρ : ℂ) :=
      mod_cast (div_mul_cancel₀ (K ^ 2 * (M.μ_e + M.μ_c)) hρ).symm
    have hb_eq : 2 * (M.μ_c : ℂ) * (K : ℂ) = (b : ℂ) * (M.ρ : ℂ) :=
      mod_cast (div_mul_cancel₀ (2 * M.μ_c * K) hρ).symm
    have hc_eq : 2 * (M.μ_c : ℂ) * (K : ℂ) =
        (c : ℂ) * ((M.ρ : ℂ) * (M.j : ℂ) * (M.μ_e : ℂ) * (M.τ_c : ℂ) ^ 2) :=
      mod_cast (div_mul_cancel₀ (2 * M.μ_c * K) hJ).symm
    have hd_eq : (M.μ_e : ℂ) * (M.L_c : ℂ) ^ 2 * (K : ℂ) ^ 2 * ((M.α₁ : ℂ) + (M.α₂ : ℂ)) +
        4 * (M.μ_c : ℂ) = (d : ℂ) * ((M.ρ : ℂ) * (M.j : ℂ) * (M.μ_e : ℂ) * (M.τ_c : ℂ) ^ 2) :=
      mod_cast (div_mul_cancel₀ (M.μ_e * M.L_c ^ 2 * K ^ 2 * (M.α₁ + M.α₂) + 4 * M.μ_c) hJ).symm
    rw [inertiaMatrixHat_def]; ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, w, Matrix.mulVec,
        dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Fin.sum_univ_three, Pi.smul_apply,
        smul_eq_mul, acousticMatrixQ2_apply_00, acousticMatrixQ2_apply_01,
        acousticMatrixQ2_apply_02, acousticMatrixQ2_apply_10, acousticMatrixQ2_apply_11,
        acousticMatrixQ2_apply_12, acousticMatrixQ2_apply_20, acousticMatrixQ2_apply_21,
        acousticMatrixQ2_apply_22, Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.ofReal_add,
        Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_pow, mul_zero, zero_mul, add_zero,
        zero_add, mul_one, hω]
    · rw [ha_eq, hb_eq]; linear_combination (M.ρ : ℂ) * hq
    · rw [hc_eq, hd_eq]; ring
  have h1 := hz_pos z1 (Or.inl rfl); have h2 := hz_pos z2 (Or.inr rfl)
  have hz12 : z1 * z2 = ((a * d - b * c : ℝ) : ℂ) := by
    dsimp [z1, z2]; rw [show (((a + d : ℝ) : ℂ) / 2 + δ / 2) * (((a + d : ℝ) : ℂ) / 2 - δ / 2) =
      (((a + d : ℝ) : ℂ) ^ 2 - δ ^ 2) / 4 by ring, hδ]; dsimp [disc]; push_cast; ring
  have hprod_pos : 0 < a * d - b * c := by
    have hre : (z1 * z2).re = a * d - b * c := by rw [hz12, Complex.ofReal_re]
    rw [← hre, Complex.mul_re, h1.1, h2.1, mul_zero, sub_zero]; exact mul_pos h1.2 h2.2
  rwa [show a * d - b * c = K ^ 2 * (K ^ 2 * M.μ_e * M.L_c ^ 2 * (M.μ_e + M.μ_c) *
      (M.α₁ + M.α₂) + 4 * M.μ_e * M.μ_c) / (M.ρ * (M.ρ * M.j * M.μ_e * M.τ_c ^ 2)) by
    dsimp [a, b, c, d]; field_simp [hρ, hJ]; ring] at hprod_pos

/-- Sharp necessary and sufficient criterion for `AdmitsOnlyRealPositivePlaneWaves M ξ` under
the standing positivity hypotheses `M.HasPositiveInertia` (Proposition 2.1, repaired). -/
theorem admitsOnlyRealPositivePlaneWaves_iff_conditions {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) {ξ : Fin 3 → ℝ} (hξ₂ : ξ 2 = 0) (hξ : ξ ≠ 0) :
    AdmitsOnlyRealPositivePlaneWaves M ξ ↔ 0 < M.μ_e ∧
      ((0 < M.μ_c ∧ 0 ≤ M.α₁ + M.α₂ ∧ 0 ≤ 2 * M.α₁ + M.α₃) ∨
        (M.μ_c = 0 ∧ 0 < M.α₁ + M.α₂ ∧ 0 < 2 * M.α₁ + M.α₃)) := by
  have hI_orig := hI; rw [CosseratMaterial.hasPositiveInertia_iff] at hI
  have hr_pos := planarDirNorm_pos_of_ne hξ₂ hξ; have hr : planarDirNorm ξ ≠ 0 := hr_pos.ne'
  set R := planarRotationMatrix ξ; set Rc : Matrix (Fin 3) (Fin 3) ℂ := R.map (algebraMap ℝ ℂ)
  have hRc1 : Rcᵀ * Rc = 1 := by rw [map_transpose_ofReal, ← Matrix.map_mul,
    planarRotationMatrix_transpose_mul_self hξ₂ hξ, map_one_ofReal]
  have hRc2 : Rc * Rcᵀ = 1 := by rw [map_transpose_ofReal, ← Matrix.map_mul,
    planarRotationMatrix_mul_transpose hξ₂ hξ, map_one_ofReal]
  have hQc (k : ℝ) : Rcᵀ * (acousticMatrixQ2Planar M ξ k).map (algebraMap ℝ ℂ) * Rc =
      (acousticMatrixQ2 M ![1, 0, 0] (k * planarDirNorm ξ)).map (algebraMap ℝ ℂ) := by
    rw [map_transpose_ofReal, ← Matrix.map_mul, ← Matrix.map_mul,
      planarRotationMatrix_congr_acousticMatrixQ2Planar M hξ₂ hξ k]
  have hIc : Rcᵀ * (inertiaMatrixHat M).map (algebraMap ℝ ℂ) * Rc =
      (inertiaMatrixHat M).map (algebraMap ℝ ℂ) := by rw [map_transpose_ofReal,
    ← Matrix.map_mul, ← Matrix.map_mul, planarRotationMatrix_comm_inertiaMatrixHat M hξ₂ hξ]
  have hrot_equiv (k : ℝ) (ω : ℂ) (w : Fin 3 → ℂ) :
      ((acousticMatrixQ2Planar M ξ k).map (algebraMap ℝ ℂ) *ᵥ w =
        (ω ^ 2) • ((inertiaMatrixHat M).map (algebraMap ℝ ℂ) *ᵥ w)) ↔
      ((acousticMatrixQ2 M ![1, 0, 0] (k * planarDirNorm ξ)).map (algebraMap ℝ ℂ) *ᵥ (Rcᵀ *ᵥ w) =
        (ω ^ 2) • ((inertiaMatrixHat M).map (algebraMap ℝ ℂ) *ᵥ (Rcᵀ *ᵥ w))) := by
    have hL (v : Fin 3 → ℂ) : Rc *ᵥ (Rcᵀ *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, hRc2, Matrix.one_mulVec]
    have hact (A : Matrix (Fin 3) (Fin 3) ℂ) :
        (Rcᵀ * A * Rc) *ᵥ (Rcᵀ *ᵥ w) = Rcᵀ *ᵥ (A *ᵥ w) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hL w]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 := congrArg (Rcᵀ *ᵥ ·) h; rw [Matrix.mulVec_smul] at h1
      rwa [← hQc k, ← hIc, hact, hact]
    · rw [← hQc k, ← hIc, hact, hact] at h
      have h1 := congrArg (Rc *ᵥ ·) h; rwa [Matrix.mulVec_smul, hL, hL] at h1
  have hRc_ne (w : Fin 3 → ℂ) : w ≠ 0 ↔ Rcᵀ *ᵥ w ≠ 0 := ⟨fun hw h0 ↦ hw (by
    rw [← Matrix.one_mulVec w, ← hRc2, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]),
    fun h0 hw ↦ h0 (by rw [hw, Matrix.mulVec_zero])⟩
  have he1_of_hadm (hadm : AdmitsOnlyRealPositivePlaneWaves M ξ) (K : ℝ) (hK : 0 < K) (ω : ℂ)
      (w' : Fin 3 → ℂ) (hw' : w' ≠ 0)
      (heig' : (acousticMatrixQ2 M ![1, 0, 0] K).map (algebraMap ℝ ℂ) *ᵥ w' =
        (ω ^ 2) • ((inertiaMatrixHat M).map (algebraMap ℝ ℂ) *ᵥ w')) :
      (ω ^ 2).im = 0 ∧ 0 < (ω ^ 2).re := by
    obtain ⟨_, huniv⟩ := hadm (K / planarDirNorm ξ) (div_pos hK hr_pos)
    let w : Fin 3 → ℂ := Rc *ᵥ w'
    have hw'_eq : Rcᵀ *ᵥ w = w' := by rw [Matrix.mulVec_mulVec, hRc1, Matrix.one_mulVec]
    rw [← div_mul_cancel₀ K hr, ← hw'_eq] at heig'
    exact huniv ω w ((hRc_ne w).mpr (hw'_eq.symm ▸ hw'))
      ((satisfiesComplexCosseratPDE_planeWave_iff M hξ₂ _ ω w).mpr ((hrot_equiv _ ω w).mpr heig'))
  constructor
  · intro hadm; rcases hI with ⟨hρ, hj, hLc, hτ⟩; have he1 := he1_of_hadm hadm
    have hμe_ne : M.μ_e ≠ 0 := fun hμe0 ↦ by
      by_cases hμc0 : M.μ_c = 0
      · have hbad := (he1 1 zero_lt_one (1 + Complex.I) (Pi.single (M := fun _ : Fin 3 ↦ ℂ) 1 1)
          (single_ne_zero 1) (by rw [inertiaMatrixHat_def]; ext i; fin_cases i <;>
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hμe0, hμc0])).1
        simp [sq, Complex.mul_im] at hbad
      · have hbad := (he1 1 zero_lt_one 0 ![2, 0, -1]
          (fun h0 ↦ by have := congrFun h0 0; simp at this) (by
            rw [inertiaMatrixHat_def]; ext i; fin_cases i <;>
              simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hμe0] <;> ring)).2
        simp at hbad
    have hmode_11_quot (K : ℝ) (hK : 0 < K) :
        0 < (M.μ_e * M.L_c ^ 2 * K ^ 2 * (2 * M.α₁ + M.α₃) + 4 * M.μ_c) /
          (M.ρ * M.j * M.μ_e * M.τ_c ^ 2) := by
      have hJ_ne : M.ρ * M.j * M.μ_e * M.τ_c ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hρ.ne' hj.ne') hμe_ne) (pow_ne_zero 2 hτ.ne')
      let lam : ℝ := (M.μ_e * M.L_c ^ 2 * K ^ 2 * (2 * M.α₁ + M.α₃) + 4 * M.μ_c) /
        (M.ρ * M.j * M.μ_e * M.τ_c ^ 2)
      obtain ⟨ω, hω⟩ := complex_sq_root_exists (lam : ℂ)
      have hpos := (he1 K hK ω (Pi.single (M := fun _ : Fin 3 ↦ ℂ) 1 1) (single_ne_zero 1)
        (e1_basis_mode_eig 1 (fun j hj ↦ by fin_cases j <;> simp at hj ⊢)
          (by simp [lam, div_mul_cancel₀ _ hJ_ne]) hω)).2
      rwa [hω, Complex.ofReal_re] at hpos
    have hμe_pos : 0 < M.μ_e := by
      rcases lt_trichotomy M.μ_e 0 with hlt | heq | hgt
      · exfalso
        have hJ_neg : M.ρ * M.j * M.μ_e * M.τ_c ^ 2 < 0 := by
          have : 0 < -M.μ_e := neg_pos.mpr hlt
          linarith [show 0 < M.ρ * M.j * (-M.μ_e) * M.τ_c ^ 2 by positivity]
        have hμc_le : M.μ_c ≤ 0 := by
          by_contra hgt0; push Not at hgt0; obtain ⟨K, hK, hnum⟩ := exists_sq_mul_add_pos
            (A := M.μ_e * M.L_c ^ 2 * (2 * M.α₁ + M.α₃)) (C := 4 * M.μ_c) (by positivity)
          linarith [hmode_11_quot K hK, div_neg_of_pos_of_neg
            (show 0 < M.μ_e * M.L_c ^ 2 * K ^ 2 * (2 * M.α₁ + M.α₃) + 4 * M.μ_c by linarith)
            hJ_neg]
        by_cases hμc0 : M.μ_c = 0
        · obtain ⟨ω, hω⟩ := complex_sq_root_exists ((M.μ_e / M.ρ : ℝ) : ℂ)
          have hpos := (he1 1 zero_lt_one ω (Pi.single (M := fun _ : Fin 3 ↦ ℂ) 0 1)
            (single_ne_zero 0) (e1_basis_mode_eig 0
              (fun j hj ↦ by fin_cases j <;> simp at hj ⊢; simp [hμc0])
              (by simp [hμc0, div_mul_cancel₀ _ hρ.ne']) hω)).2
          rw [hω, Complex.ofReal_re] at hpos; linarith [div_neg_of_neg_of_pos hlt hρ]
        · have hμc_neg : M.μ_c < 0 := lt_of_le_of_ne hμc_le hμc0
          obtain ⟨K0, hK0, hnum0_inner⟩ := exists_sq_mul_add_pos (C := 4 * M.μ_e * M.μ_c)
            (A := M.μ_e * M.L_c ^ 2 * (M.μ_e + M.μ_c) * (M.α₁ + M.α₂)) (by nlinarith)
          have hdet0 := coupled_block_det_pos_of_e1_modes hρ.ne' hJ_neg.ne hμc0 K0 hK0.ne'
            (he1 K0 hK0)
          linarith [div_neg_of_pos_of_neg (mul_pos (sq_pos_of_ne_zero hK0.ne')
            (show 0 < K0 ^ 2 * M.μ_e * M.L_c ^ 2 * (M.μ_e + M.μ_c) * (M.α₁ + M.α₂) +
              4 * M.μ_e * M.μ_c by linarith)) (mul_neg_of_pos_of_neg hρ hJ_neg)]
      · exact absurd heq hμe_ne
      · exact hgt
    refine ⟨hμe_pos, ?_⟩; have hJ_pos : 0 < M.ρ * M.j * M.μ_e * M.τ_c ^ 2 := by positivity
    have hmode_11 (K : ℝ) (hK : 0 < K) :
        0 < M.μ_e * M.L_c ^ 2 * K ^ 2 * (2 * M.α₁ + M.α₃) + 4 * M.μ_c :=
      (div_pos_iff_of_pos_right hJ_pos).mp (hmode_11_quot K hK)
    have hμc_nonneg : 0 ≤ M.μ_c := by
      by_contra hlt0; push Not at hlt0; obtain ⟨K, hK, hpos⟩ := exists_sq_mul_add_pos
        (A := -(M.μ_e * M.L_c ^ 2 * (2 * M.α₁ + M.α₃))) (C := -4 * M.μ_c) (by linarith)
      linarith [hmode_11 K hK]
    have hα13_nonneg : 0 ≤ 2 * M.α₁ + M.α₃ := by
      by_contra hlt0; push Not at hlt0; obtain ⟨K, hK, hneg⟩ := exists_sq_mul_add_neg
        (C := 4 * M.μ_c) (mul_neg_of_pos_of_neg (a := M.μ_e * M.L_c ^ 2) (by positivity) hlt0)
      linarith [hmode_11 K hK]
    by_cases hμc0 : M.μ_c = 0
    · right; refine ⟨hμc0, ?_, ?_⟩
      · by_contra hle; push Not at hle
        let lam : ℝ := (M.μ_e * M.L_c ^ 2 * (M.α₁ + M.α₂)) / (M.ρ * M.j * M.μ_e * M.τ_c ^ 2)
        obtain ⟨ω, hω⟩ := complex_sq_root_exists (lam : ℂ)
        have hpos := (he1 1 zero_lt_one ω (Pi.single (M := fun _ : Fin 3 ↦ ℂ) 2 1)
          (single_ne_zero 2) (e1_basis_mode_eig 2
            (fun j hj ↦ by fin_cases j <;> simp at hj ⊢; simp [hμc0])
            (by simp [hμc0, lam, div_mul_cancel₀ _ hJ_pos.ne']) hω)).2
        rw [hω, Complex.ofReal_re] at hpos
        linarith [div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
          (a := M.μ_e * M.L_c ^ 2) (by positivity) hle) hJ_pos.le]
      · have h1 := hmode_11 1 zero_lt_one; rw [hμc0] at h1
        exact pos_of_mul_pos_right
          (show 0 < (M.μ_e * M.L_c ^ 2 * 1 ^ 2) * (2 * M.α₁ + M.α₃) by linarith) (by positivity)
    · have hμc_pos : 0 < M.μ_c := lt_of_le_of_ne hμc_nonneg (Ne.symm hμc0)
      left; refine ⟨hμc_pos, ?_, hα13_nonneg⟩; by_contra hlt0; push Not at hlt0
      obtain ⟨K, hK, hneg⟩ := exists_sq_mul_add_neg (C := 4 * M.μ_e * M.μ_c)
        (mul_neg_of_pos_of_neg (a := M.μ_e * M.L_c ^ 2 * (M.μ_e + M.μ_c)) (by positivity) hlt0)
      have hdet := coupled_block_det_pos_of_e1_modes hρ.ne' hJ_pos.ne' hμc0 K hK.ne' (he1 K hK)
      linarith [div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hK.ne')
        (show K ^ 2 * M.μ_e * M.L_c ^ 2 * (M.μ_e + M.μ_c) * (M.α₁ + M.α₂) +
          4 * M.μ_e * M.μ_c < 0 by linarith)) (mul_pos hρ hJ_pos)]
  · rintro ⟨hμe, hbranch⟩ k hk; rcases hI with ⟨hρ, hj, hLc, hτ⟩
    have hJ : 0 < M.ρ * M.j * M.μ_e * M.τ_c ^ 2 := by positivity
    set K := k * planarDirNorm ξ; have hK : 0 < K := mul_pos hk hr_pos; constructor
    · obtain ⟨ω, w', hw', heig'⟩ := exists_e1_mode_of_pos_inertia hI_orig hμe K
      let w : Fin 3 → ℂ := Rc *ᵥ w'
      have hw'_eq : Rcᵀ *ᵥ w = w' := by rw [Matrix.mulVec_mulVec, hRc1, Matrix.one_mulVec]
      rw [← hw'_eq] at heig'
      exact ⟨ω, w, (hRc_ne w).mpr (hw'_eq.symm ▸ hw'),
        (satisfiesComplexCosseratPDE_planeWave_iff M hξ₂ k ω w).mpr
          ((hrot_equiv k ω w).mpr heig')⟩
    · intro ω w hw hpde
      have heig' := (hrot_equiv k ω w).mp
        ((satisfiesComplexCosseratPDE_planeWave_iff M hξ₂ k ω w).mp hpde)
      have hQ_pos (x : Fin 3 → ℝ) (hx : x ≠ 0) :
          0 < star x ⬝ᵥ (acousticMatrixQ2 M ![1, 0, 0] K *ᵥ x) := by
        rcases hbranch with ⟨hμc, hα12, hα13⟩ | ⟨hμc0, hα12, hα13⟩
        · refine quad_form_e1_pos_of_coeffs (by positivity) (by positivity) ?_ hx
          rw [show (K ^ 2 * (M.μ_e + M.μ_c)) *
              (M.μ_e * M.L_c ^ 2 * K ^ 2 * (M.α₁ + M.α₂) + 4 * M.μ_c) - (2 * M.μ_c * K) ^ 2 =
              K ^ 2 * (K ^ 2 * M.μ_e * M.L_c ^ 2 * (M.μ_e + M.μ_c) * (M.α₁ + M.α₂) +
                4 * M.μ_e * M.μ_c) by ring]; positivity
        · refine quad_form_e1_pos_of_coeffs (by rw [hμc0, add_zero]; positivity)
            (by rw [hμc0, mul_zero, add_zero]; positivity) ?_ hx
          rw [hμc0]; simp only [add_zero, mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, sub_zero]; positivity
      have hI_pos (x : Fin 3 → ℝ) (hx : x ≠ 0) : 0 < star x ⬝ᵥ (inertiaMatrixHat M *ᵥ x) := by
        rw [inertiaMatrixHat_def]; simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal,
          Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        rcases ne_or_eq (x 0) 0 with hx0 | hx0
        · nlinarith [mul_pos hρ (sq_pos_of_ne_zero hx0), mul_nonneg hJ.le (sq_nonneg (x 1)),
            mul_nonneg hJ.le (sq_nonneg (x 2))]
        · rcases ne_or_eq (x 1) 0 with hx1 | hx1
          · nlinarith [mul_pos hJ (sq_pos_of_ne_zero hx1), mul_nonneg hρ.le (sq_nonneg (x 0)),
              mul_nonneg hJ.le (sq_nonneg (x 2))]
          · have hx2 : x 2 ≠ 0 := fun h2 ↦ hx (by ext i; fin_cases i <;> simp [hx0, hx1, h2])
            nlinarith [mul_pos hJ (sq_pos_of_ne_zero hx2), mul_nonneg hρ.le (sq_nonneg (x 0)),
              mul_nonneg hJ.le (sq_nonneg (x 1))]
      exact real_symm_generalized_eigenvalue_pos (isSymm_acousticMatrixQ2 M ![1, 0, 0] K)
        (isSymm_inertiaMatrixHat M) hQ_pos hI_pos ((hRc_ne w).mp hw) heig'

/-- Proposition 2.1 (forward direction): under Eq. (2.11) and `HasPositiveInertia`, every
nonzero planar direction `ξ = (ξ₀, ξ₁, 0)` admits only real positive plane-wave squared
frequencies `ω² > 0` for all `k > 0`. -/
theorem prop_real_plane_waves_of_waveConditions {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hW : M.HasWaveConditions)
    {ξ : Fin 3 → ℝ} (hξ₂ : ξ 2 = 0) (hξ : ξ ≠ 0) : AdmitsOnlyRealPositivePlaneWaves M ξ := by
  rw [admitsOnlyRealPositivePlaneWaves_iff_conditions hI hξ₂ hξ,
    CosseratMaterial.hasWaveConditions_iff] at *
  rcases hW with ⟨hμe, hμc, hα12, hα13⟩; exact ⟨hμe, Or.inl ⟨hμc, hα12.le, hα13.le⟩⟩

/-- Adjoining genuine Cosserat coupling (`μ_c ≠ 0`) and curvature non-degeneracy
(`α₁ + α₂ ≠ 0`, `2 α₁ + α₃ ≠ 0`) to `AdmitsOnlyRealPositivePlaneWaves` recovers Eq. (2.11)
(`M.HasWaveConditions`). -/
theorem hasWaveConditions_iff_planeWaves_and_elliptic {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) {ξ : Fin 3 → ℝ} (hξ₂ : ξ 2 = 0) (hξ : ξ ≠ 0) :
    M.HasWaveConditions ↔ AdmitsOnlyRealPositivePlaneWaves M ξ ∧
      M.μ_c ≠ 0 ∧ M.α₁ + M.α₂ ≠ 0 ∧ 2 * M.α₁ + M.α₃ ≠ 0 := by
  rw [CosseratMaterial.hasWaveConditions_iff,
    admitsOnlyRealPositivePlaneWaves_iff_conditions hI hξ₂ hξ]
  refine ⟨fun ⟨hμe, hμc, hα12, hα13⟩ ↦
    ⟨⟨hμe, Or.inl ⟨hμc, hα12.le, hα13.le⟩⟩, hμc.ne', hα12.ne', hα13.ne'⟩, ?_⟩
  rintro ⟨⟨hμe, ⟨hμc, hα12, hα13⟩ | ⟨hμc0, _, _⟩⟩, hμc_ne, hα12_ne, hα13_ne⟩
  · exact ⟨hμe, hμc, lt_of_le_of_ne hα12 (Ne.symm hα12_ne), lt_of_le_of_ne hα13 (Ne.symm hα13_ne)⟩
  · exact absurd hμc0 hμc_ne

/-- Coupled zero-curvature Cosserat material (`μ_e = μ_c = 1`, `α₁ = α₂ = α₃ = 0`), witnessing
that `AdmitsOnlyRealPositivePlaneWaves` does not imply Eq. (2.11) without curvature
non-degeneracy. -/
@[nolint defsWithUnderscore]
def zeroCurvatureCosseratMaterial : CosseratMaterial := ⟨1, 1, 1, 1, 0, 0, 0, 1, 1, 1⟩
theorem zeroCurvatureCosseratMaterial_def :
    zeroCurvatureCosseratMaterial = ⟨1, 1, 1, 1, 0, 0, 0, 1, 1, 1⟩ := by rfl
theorem zeroCurvatureCosseratMaterial_hasPositiveInertia :
    zeroCurvatureCosseratMaterial.HasPositiveInertia := by
  norm_num [CosseratMaterial.hasPositiveInertia_iff, zeroCurvatureCosseratMaterial_def]
theorem not_zeroCurvatureCosseratMaterial_hasWaveConditions :
    ¬ zeroCurvatureCosseratMaterial.HasWaveConditions := by
  norm_num [CosseratMaterial.hasWaveConditions_iff, zeroCurvatureCosseratMaterial_def]

/-- Counterexample to unguarded necessity in Proposition 2.1:
`zeroCurvatureCosseratMaterial` has positive inertia and admits only real positive plane waves
in every nonzero planar direction `ξ = (ξ₀, ξ₁, 0)`, yet violates Eq. (2.11). -/
theorem counterexample_prop_real_plane_waves_necessity :
    zeroCurvatureCosseratMaterial.HasPositiveInertia ∧
      (∀ ξ : Fin 3 → ℝ, ξ 2 = 0 → ξ ≠ 0 →
        AdmitsOnlyRealPositivePlaneWaves zeroCurvatureCosseratMaterial ξ) ∧
      ¬ zeroCurvatureCosseratMaterial.HasWaveConditions := by
  refine ⟨zeroCurvatureCosseratMaterial_hasPositiveInertia, fun ξ hξ₂ hξ ↦ ?_,
    not_zeroCurvatureCosseratMaterial_hasWaveConditions⟩
  rw [admitsOnlyRealPositivePlaneWaves_iff_conditions
    zeroCurvatureCosseratMaterial_hasPositiveInertia hξ₂ hξ]
  norm_num [zeroCurvatureCosseratMaterial_def]
end Papers.arxiv_2505_11103
