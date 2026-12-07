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

public import Papers.arxiv_2504_20576.OscFreeSymplectic
public import Papers.arxiv_2504_20576.BirkhoffSymplectic
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Finite-Mode Orthonormal Schwartz KGW Galerkin Normal Form

This module specializes the finite-dimensional canonical symplectic normal-form theorem of
`OscFreeSymplectic` to the `N`-mode orthonormal Schwartz Galerkin truncation of the real
Klein--Gordon--Wave (KGW) Hamiltonian `kgwRealHam` under standard Lean axioms (`arXiv:2504.20576v2`,
Marangon, Ponno, and Zanelli).

## Main declarations

- `Papers.«arxiv-2504.20576».galerkinField`, `Papers.«arxiv-2504.20576».galerkinRealEmbed`,
  `Papers.«arxiv-2504.20576».galerkinKGWH1`
- `Papers.«arxiv-2504.20576».kgwRealH_galerkinRealEmbed`,
  `Papers.«arxiv-2504.20576».kgwRealK_galerkinRealEmbed`,
  `Papers.«arxiv-2504.20576».kgwRealH0_galerkinRealEmbed`,
  `Papers.«arxiv-2504.20576».kgwRealH1_galerkinRealEmbed`,
  `Papers.«arxiv-2504.20576».kgwRealHam_galerkinRealEmbed`
- `Papers.«arxiv-2504.20576».contDiff_galerkinKGWH1`,
  `Papers.«arxiv-2504.20576».galerkinKGWH1_noFreePCLM`,
  `Papers.«arxiv-2504.20576».galerkinKGWH1_quadFreeQ`,
  `Papers.«arxiv-2504.20576».galerkinKGW_normalForm_order_two`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.20576v2`):
- Subsection 3.3 (`\label{sec:harmOscFreeParti}`, `\eqref{eq:KGW_basisFuncNotation}`,
  lines 619--636): finite-mode `L²`-orthonormal Galerkin cutoff of `H_\varepsilon` on coupled
  harmonic-oscillator and free-particle coordinates.
- Section 3 (`\label{thm:normalForm}`, `\eqref{eq:hamNormForm_mainRes}`, lines 430--449): smooth
  canonical symplectomorphism normal form `H_\varepsilon \circ \mathcal{C}^{-1} = H_0 +
  \varepsilon Z_1 + \varepsilon^2 Z_2 + O(\varepsilon^3)` on the Galerkin truncation.

-/

public section

noncomputable section

namespace Papers.arxiv_2504_20576

open MeasureTheory Filter Asymptotics Set
open scoped Topology InnerProductSpace SchwartzMap NNReal

/-! ### Specialization to Finite-Mode Orthonormal Schwartz KGW Galerkin Projections -/

section GalerkinKGW
local notation "GP" N => OscFreePhase (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N))
local notation "pb" => oscFreeSymplectic.poissonBracket
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Finite-mode Schwartz field `∑ j, v_j φ_j` synthesized from Euclidean mode coordinates `v`. -/
def galerkinField {N : ℕ} (φ : Fin N → 𝓢(E, ℝ)) (v : EuclideanSpace ℝ (Fin N)) : 𝓢(E, ℝ) :=
  ∑ j, v j • φ j
theorem galerkinField_def {N : ℕ} (φ : Fin N → 𝓢(E, ℝ)) (v : EuclideanSpace ℝ (Fin N)) :
    galerkinField φ v = ∑ j, v j • φ j := by rfl

/-- Canonical real-coordinate Galerkin phase-space embedding
`(u, q, p_u, p_q) ↦ (∑ u_j φ_j, ∑ p_{u,j} φ_j, ∑ q_j φ_j, ∑ p_{q,j} φ_j)` into
`RealFieldPhaseSpace E`. -/
def galerkinRealEmbed {N : ℕ} (φ : Fin N → 𝓢(E, ℝ)) (x : GP N) : RealFieldPhaseSpace E :=
  (galerkinField φ (oscU x), galerkinField φ (oscP x),
    galerkinField φ (freeQ x), galerkinField φ (freeP x))
theorem galerkinRealEmbed_def {N : ℕ} (φ : Fin N → 𝓢(E, ℝ)) (x : GP N) :
    galerkinRealEmbed φ x = (galerkinField φ (oscU x), galerkinField φ (oscP x),
      galerkinField φ (freeQ x), galerkinField φ (freeP x)) := by rfl
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Finite-mode Galerkin truncation of the KGW perturbation Hamiltonian `kgwRealH1`. -/
def galerkinKGWH1 {N : ℕ} (φ : Fin N → 𝓢(E, ℝ)) (x : GP N) : ℝ :=
  (kgwRealH1 (galerkinRealEmbed φ x)).re
theorem galerkinKGWH1_def {N : ℕ} (φ : Fin N → 𝓢(E, ℝ)) (x : GP N) :
    galerkinKGWH1 φ x = (kgwRealH1 (galerkinRealEmbed φ x)).re := by rfl
private def schwartzIntLM : 𝓢(E, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ y, f y
  map_add' f g := integral_add f.integrable g.integrable
  map_smul' c f := by simp [smul_apply, integral_const_mul]
private def schwartzMulLM : 𝓢(E, ℝ) →ₗ[ℝ] 𝓢(E, ℝ) →ₗ[ℝ] 𝓢(E, ℝ) where
  toFun f := { toFun := fun g ↦ schwartzMul f g
               map_add' := fun g h ↦ by ext y; simp [mul_add]
               map_smul' := fun c g ↦ by ext y; simp [mul_left_comm] }
  map_add' f g := LinearMap.ext fun h ↦ by ext y; simp [add_mul]
  map_smul' c f := LinearMap.ext fun h ↦ by ext y; simp [mul_assoc]
private def gradDotLM : 𝓢(E, ℝ) →ₗ[ℝ] 𝓢(E, ℝ) →ₗ[ℝ] 𝓢(E, ℝ) where
  toFun f :=
    { toFun := fun g ↦ gradDot f g, map_add' := gradDot_add_right f,
      map_smul' := fun c g ↦ gradDot_smul_right c f g }
  map_add' f g := LinearMap.ext (gradDot_add_left f g)
  map_smul' c f := LinearMap.ext (gradDot_smul_left c f)
private theorem integral_sq_galerkinField {N : ℕ} {φ : Fin N → 𝓢(E, ℝ)}
    (hφ : ∀ j k, ∫ y, φ j y * φ k y = if j = k then 1 else 0) (v : EuclideanSpace ℝ (Fin N)) :
    ∫ y, (galerkinField φ v y) ^ 2 = ‖v‖ ^ 2 := by
  have heq : (∫ y, (galerkinField φ v y) ^ 2) =
      schwartzIntLM (schwartzMulLM (galerkinField φ v) (galerkinField φ v)) := by
    simp [schwartzIntLM, schwartzMulLM, sq]
  rw [heq, galerkinField_def, map_sum, PiLp.norm_sq_eq_of_L2 (fun _ : Fin N ↦ ℝ) v]
  simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      v k * (v j * schwartzIntLM ((schwartzMulLM (φ j)) (φ k))) =
        if j = k then (v k) ^ 2 else 0 := fun j _ ↦ by
    dsimp [schwartzIntLM, schwartzMulLM]; simp_rw [schwartzMul_apply]
    rw [hφ j k]; by_cases hjk : j = k <;> simp [hjk, sq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' Finset.univ k, Real.norm_eq_abs, sq_abs]; simp

/-- Pullback of `kgwRealH` along an orthonormal Schwartz Galerkin embedding equals `oscHam`. -/
theorem kgwRealH_galerkinRealEmbed {N : ℕ} {φ : Fin N → 𝓢(E, ℝ)}
    (hφ : ∀ j k, ∫ y, φ j y * φ k y = if j = k then 1 else 0) (x : GP N) :
    kgwRealH (galerkinRealEmbed φ x) = (oscHam x : ℂ) := by
  let fpu := schwartzMul (galerkinField φ (oscP x)) (galerkinField φ (oscP x))
  let fu := schwartzMul (galerkinField φ (oscU x)) (galerkinField φ (oscU x))
  rw [kgwRealH_def, integral_complex_ofReal]; congr 1
  rw [show (fun y ↦ ((galerkinRealEmbed φ x).2.1 y ^ 2 + (galerkinRealEmbed φ x).1 y ^ 2) / 2) =
      fun y ↦ (1 / 2 : ℝ) * (fpu y + fu y) from funext fun _ ↦ by
    simp [galerkinRealEmbed, fpu, fu, sq]; ring,
    integral_const_mul, integral_add fpu.integrable fu.integrable,
    show ∫ y, fpu y = ‖oscP x‖ ^ 2 by simpa [fpu, sq] using integral_sq_galerkinField hφ (oscP x),
    show ∫ y, fu y = ‖oscU x‖ ^ 2 by simpa [fu, sq] using integral_sq_galerkinField hφ (oscU x),
    oscHam_def]; ring

/-- Pullback of `kgwRealK` along an orthonormal Schwartz Galerkin embedding equals `freeHam`. -/
theorem kgwRealK_galerkinRealEmbed {N : ℕ} {φ : Fin N → 𝓢(E, ℝ)}
    (hφ : ∀ j k, ∫ y, φ j y * φ k y = if j = k then 1 else 0) (x : GP N) :
    kgwRealK (galerkinRealEmbed φ x) = (freeHam x : ℂ) := by
  rw [kgwRealK_def, integral_complex_ofReal]; congr 1
  rw [show (fun y ↦ (galerkinRealEmbed φ x).2.2.2 y ^ 2 / 2) =
      fun y ↦ (1 / 2 : ℝ) * (galerkinField φ (freeP x) y) ^ 2 from funext fun _ ↦ by
    simp [galerkinRealEmbed]; ring,
    integral_const_mul, integral_sq_galerkinField hφ (freeP x), freeHam_def]; ring
theorem kgwRealH0_galerkinRealEmbed {N : ℕ} {φ : Fin N → 𝓢(E, ℝ)}
    (hφ : ∀ j k, ∫ y, φ j y * φ k y = if j = k then 1 else 0) (x : GP N) :
    kgwRealH0 (galerkinRealEmbed φ x) = (oscFreeH0 x : ℂ) := by
  rw [kgwRealH0_def, kgwRealH_galerkinRealEmbed hφ, kgwRealK_galerkinRealEmbed hφ, oscFreeH0_apply]
  push_cast; rfl
theorem kgwRealH1_galerkinRealEmbed {N : ℕ} (φ : Fin N → 𝓢(E, ℝ)) (x : GP N) :
    kgwRealH1 (galerkinRealEmbed φ x) = (galerkinKGWH1 φ x : ℂ) := by
  rw [galerkinKGWH1, kgwRealH1_def, integral_complex_ofReal, Complex.ofReal_re]

/-- Pullback of `kgwRealHam ε` along an orthonormal Schwartz Galerkin embedding equals
`oscFreeH0 + ε • galerkinKGWH1 φ`. -/
theorem kgwRealHam_galerkinRealEmbed {N : ℕ} {φ : Fin N → 𝓢(E, ℝ)}
    (hφ : ∀ j k, ∫ y, φ j y * φ k y = if j = k then 1 else 0) (ε : ℝ) (x : GP N) :
    kgwRealHam ε (galerkinRealEmbed φ x) = ((oscFreeH0 x + ε * galerkinKGWH1 φ x : ℝ) : ℂ) := by
  rw [kgwRealHam_def, kgwRealH0_galerkinRealEmbed hφ, kgwRealH1_galerkinRealEmbed]; push_cast; rfl
private theorem galerkinKGWH1_eq_poly {N : ℕ} (φ : Fin N → 𝓢(E, ℝ)) (x : GP N) :
    galerkinKGWH1 φ x =
      (1 / 2 : ℝ) * ((∑ k, ∑ j, oscU x k * (oscU x j * ∫ y, gradDot (φ j) (φ k) y)) +
        ∑ k, ∑ j, freeQ x k * (freeQ x j * ∫ y, gradDot (φ j) (φ k) y)) +
      ∑ k, ∑ j, ∑ i, oscU x k * (oscU x j * (freeQ x i * ∫ y, φ i y * (φ j y * φ k y))) := by
  rw [galerkinKGWH1_def, kgwRealH1_def, integral_complex_ofReal, Complex.ofReal_re]
  let fu := galerkinField φ (oscU x); let fq := galerkinField φ (freeQ x)
  have hlin : schwartzIntLM (((1 / 2 : ℝ) • (gradDotLM fu fu + gradDotLM fq fq)) +
      schwartzMulLM fq (schwartzMulLM fu fu)) =
      (1 / 2 : ℝ) * (schwartzIntLM (gradDotLM fu fu) + schwartzIntLM (gradDotLM fq fq)) +
      schwartzIntLM (schwartzMulLM fq (schwartzMulLM fu fu)) := by
    rw [map_add, map_smul, map_add, smul_eq_mul]
  have hint_eq : (∫ y, (gradDot (galerkinRealEmbed φ x).1 (galerkinRealEmbed φ x).1 y +
        gradDot (galerkinRealEmbed φ x).2.2.1 (galerkinRealEmbed φ x).2.2.1 y) / 2 +
        (galerkinRealEmbed φ x).2.2.1 y * (galerkinRealEmbed φ x).1 y ^ 2) =
      schwartzIntLM (((1 / 2 : ℝ) • (gradDotLM fu fu + gradDotLM fq fq)) +
        schwartzMulLM fq (schwartzMulLM fu fu)) := by
    dsimp [schwartzIntLM, gradDotLM, schwartzMulLM, galerkinRealEmbed, fu, fq]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp [sq]; ring
  rw [hint_eq, hlin]; dsimp [fu, fq]; rw [galerkinField_def, galerkinField_def]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  dsimp [schwartzIntLM, gradDotLM, schwartzMulLM]; simp_rw [schwartzMul_apply]
theorem contDiff_galerkinKGWH1 {N : ℕ} (φ : Fin N → 𝓢(E, ℝ)) :
    ContDiff ℝ (⊤ : ℕ∞) (galerkinKGWH1 φ) := by
  let uL := oscU (V_osc := EuclideanSpace ℝ (Fin N)) (V_free := EuclideanSpace ℝ (Fin N))
  let qL := freeQ (V_osc := EuclideanSpace ℝ (Fin N)) (V_free := EuclideanSpace ℝ (Fin N))
  have hu : ∀ j : Fin N, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ uL x j) :=
    fun j ↦ ((EuclideanSpace.proj (𝕜 := ℝ) j).comp uL).contDiff
  have hq : ∀ j : Fin N, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ qL x j) :=
    fun j ↦ ((EuclideanSpace.proj (𝕜 := ℝ) j).comp qL).contDiff
  rw [show galerkinKGWH1 φ = _ from funext (galerkinKGWH1_eq_poly φ)]
  refine (contDiff_const.mul ((ContDiff.sum fun k _ ↦ ContDiff.sum fun j _ ↦
      (hu k).mul ((hu j).mul contDiff_const)).add
    (ContDiff.sum fun k _ ↦ ContDiff.sum fun j _ ↦ (hq k).mul ((hq j).mul contDiff_const)))).add
    (ContDiff.sum fun k _ ↦ ContDiff.sum fun j _ ↦ ContDiff.sum fun i _ ↦
      (hu k).mul ((hu j).mul ((hq i).mul contDiff_const)))
theorem galerkinKGWH1_noFreePCLM {N : ℕ} (φ : Fin N → 𝓢(E, ℝ)) (x : GP N) :
    galerkinKGWH1 φ (noFreePCLM x) = galerkinKGWH1 φ x := by
  simp [galerkinKGWH1_def, kgwRealH1_def, galerkinRealEmbed_def]
theorem galerkinKGWH1_quadFreeQ {N : ℕ} (φ : Fin N → 𝓢(E, ℝ)) (x : GP N) :
    pb (pb (galerkinKGWH1 φ) freeHam) freeHam x =
      pb (pb (galerkinKGWH1 φ) freeHam) freeHam (onlyFreePCLM x) := by
  let H₁ := galerkinKGWH1 φ; have hH₁ := contDiff_galerkinKGWH1 φ
  have hquad : ∀ z : GP N, pb (pb H₁ freeHam) freeHam z =
      ∑ k, ∑ j, freeP z k * (freeP z j * ∫ y, gradDot (φ j) (φ k) y) := fun z ↦ by
    let A (j k : Fin N) : ℝ := ∫ y, gradDot (φ j) (φ k) y
    let C (i j k : Fin N) : ℝ := ∫ y, φ i y * (φ j y * φ k y)
    let c₀ : ℝ := (1 / 2 : ℝ) * ((∑ k, ∑ j, oscU z k * (oscU z j * A j k)) +
        ∑ k, ∑ j, freeQ z k * (freeQ z j * A j k)) +
      ∑ k, ∑ j, ∑ i, oscU z k * (oscU z j * (freeQ z i * C i j k))
    let c₁ : ℝ := (1 / 2 : ℝ) *
        (∑ k, ∑ j, (freeQ z k * freeP z j + freeP z k * freeQ z j) * A j k) +
      ∑ k, ∑ j, ∑ i, oscU z k * (oscU z j * (freeP z i * C i j k))
    let c₂ : ℝ := (1 / 2 : ℝ) * ∑ k, ∑ j, freeP z k * (freeP z j * A j k)
    have hpoly : ∀ t : ℝ, H₁ (freeLinearFlow t z) = c₀ + c₁ * t + c₂ * t ^ 2 := fun t ↦ by
      dsimp [H₁]; rw [galerkinKGWH1_eq_poly φ (freeLinearFlow t z)]
      simp only [oscU_freeLinearFlow, freeQ_freeLinearFlow]
      have hq_exp : ∀ k : Fin N, (freeQ z + t • freeP z) k = freeQ z k + t * freeP z k :=
        fun _ ↦ rfl
      simp_rw [hq_exp]
      have hs2 : (∑ k, ∑ j, (freeQ z k + t * freeP z k) * ((freeQ z j + t * freeP z j) * A j k)) =
          (∑ k, ∑ j, freeQ z k * (freeQ z j * A j k)) +
          t * (∑ k, ∑ j, (freeQ z k * freeP z j + freeP z k * freeQ z j) * A j k) +
          t ^ 2 * (∑ k, ∑ j, freeP z k * (freeP z j * A j k)) := by
        simp_rw [show ∀ k j, (freeQ z k + t * freeP z k) * ((freeQ z j + t * freeP z j) * A j k) =
            freeQ z k * (freeQ z j * A j k) + t * ((freeQ z k * freeP z j + freeP z k * freeQ z j)
              * A j k) + t ^ 2 * (freeP z k * (freeP z j * A j k)) from fun _ _ ↦ by ring,
          Finset.sum_add_distrib, ← Finset.mul_sum]
      have hs3 : (∑ k, ∑ j, ∑ i, oscU z k * (oscU z j *
            ((freeQ z i + t * freeP z i) * C i j k))) =
          (∑ k, ∑ j, ∑ i, oscU z k * (oscU z j * (freeQ z i * C i j k))) +
          t * (∑ k, ∑ j, ∑ i, oscU z k * (oscU z j * (freeP z i * C i j k))) := by
        simp_rw [show ∀ k j i, oscU z k * (oscU z j * ((freeQ z i + t * freeP z i) * C i j k)) =
            oscU z k * (oscU z j * (freeQ z i * C i j k)) +
            t * (oscU z k * (oscU z j * (freeP z i * C i j k))) from fun _ _ _ ↦ by ring,
          Finset.sum_add_distrib, ← Finset.mul_sum]
      change (1 / 2 : ℝ) * ((∑ k, ∑ j, oscU z k * (oscU z j * A j k)) +
          ∑ k, ∑ j, (freeQ z k + t * freeP z k) * ((freeQ z j + t * freeP z j) * A j k)) +
        ∑ k, ∑ j, ∑ i, oscU z k * (oscU z j * ((freeQ z i + t * freeP z i) * C i j k)) = _
      rw [hs2, hs3]; dsimp [c₀, c₁, c₂]; ring
    have hd1 : ∀ t : ℝ, pb H₁ freeHam (freeLinearFlow t z) = c₁ + (2 * c₂) * t := fun t ↦ by
      have hlhs := hasDerivAt_comp_freeLinearFlow (s := t) (x := z)
        ((hH₁.differentiable (by simp)) _)
      have hrhs : HasDerivAt (fun τ ↦ c₀ + c₁ * τ + c₂ * τ ^ 2) (c₁ + (2 * c₂) * t) t :=
        (((hasDerivAt_id t).const_mul c₁).const_add c₀ |>.fun_add
          ((hasDerivAt_pow 2 t).const_mul c₂)).congr_deriv (by push_cast; ring)
      rw [← funext hpoly] at hrhs; exact hlhs.unique hrhs
    have hlhs2 := hasDerivAt_comp_freeLinearFlow (s := 0) (x := z)
      (by simpa using ((contDiff_oscFreePoissonBracket hH₁ contDiff_freeHam).differentiable
        (by simp)) z)
    simp only [freeLinearFlow_zero, ContinuousLinearMap.id_apply] at hlhs2
    have hrhs2 : HasDerivAt (fun t ↦ pb H₁ freeHam (freeLinearFlow t z)) (2 * c₂) 0 := by
      rw [funext hd1]; simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * c₂)).const_add c₁
    rw [hlhs2.unique hrhs2]; dsimp [c₂, A]; ring
  rw [hquad x, hquad (onlyFreePCLM x)]; simp only [onlyFreePCLM_apply, freeP_mk]

/-- **Finite-mode KGW Galerkin symplectic normal-form theorem**: for any `L²`-orthonormal Schwartz
mode family `φ : Fin N → 𝓢(E, ℝ)` and cutoff radius `R > 0`, the time-dependent canonical
transformation `oscFreeCanonicalInv hR (contDiff_galerkinKGWH1 φ) ε` is an exact global `C^∞`
symplectomorphism with smooth two-sided inverse `oscFreeCanonicalFwd`, pulls back `kgwRealHam ε` on
`Metric.ball 0 R` to `oscFreeH0 + ε • Z₁ + ε² • Z₂ + O(ε³)`, and satisfies
`{Z₁, oscHam} = {Z₂, oscHam} = 0`. -/
theorem galerkinKGW_normalForm_order_two {N : ℕ} {φ : Fin N → 𝓢(E, ℝ)}
    (hφ : ∀ j k, ∫ y, φ j y * φ k y = if j = k then 1 else 0) {R : ℝ} (hR : 0 < R) :
    let H₁ := galerkinKGWH1 φ; let hH₁ := contDiff_galerkinKGWH1 φ
    (∀ ε x, kgwRealHam ε (galerkinRealEmbed φ x) = ((oscFreeH0 x + ε * H₁ x : ℝ) : ℂ)) ∧
    (∀ ε x u v, oscFreeSymplectic (fderiv ℝ (oscFreeCanonicalInv hR hH₁ ε) x u)
        (fderiv ℝ (oscFreeCanonicalInv hR hH₁ ε) x v) = oscFreeSymplectic u v) ∧
    (∀ ε x, oscFreeCanonicalFwd hR hH₁ ε (oscFreeCanonicalInv hR hH₁ ε x) = x ∧
      oscFreeCanonicalInv hR hH₁ ε (oscFreeCanonicalFwd hR hH₁ ε x) = x) ∧
    ((∀ x, pb (oscFreeZ1 H₁) oscHam x = 0) ∧ (∀ x, pb (oscFreeZ2 H₁) oscHam x = 0)) ∧
    (∀ x ∈ Metric.ball 0 R,
      (fun ε : ℝ ↦ (kgwRealHam ε (galerkinRealEmbed φ (oscFreeCanonicalInv hR hH₁ ε x))).re -
          (oscFreeH0 x + ε * oscFreeZ1 H₁ x + ε ^ 2 * oscFreeZ2 H₁ x))
        =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 3)) := by
  intro H₁ hH₁
  refine ⟨kgwRealHam_galerkinRealEmbed hφ, oscFreeSymplectic_fderiv_oscFreeCanonicalInv hR hH₁,
    fun ε x ↦ ⟨oscFreeCanonicalFwd_comp_inv hR hH₁ ε x, oscFreeCanonicalInv_comp_fwd hR hH₁ ε x⟩,
    ⟨poissonBracket_oscFreeZ1_oscHam hH₁, poissonBracket_oscFreeZ2_oscHam hH₁⟩, fun x hx ↦ ?_⟩
  rw [show (fun ε : ℝ ↦ (kgwRealHam ε (galerkinRealEmbed φ (oscFreeCanonicalInv hR hH₁ ε x))).re -
        (oscFreeH0 x + ε * oscFreeZ1 H₁ x + ε ^ 2 * oscFreeZ2 H₁ x)) =
      fun ε : ℝ ↦ oscFreeH0 (oscFreeCanonicalInv hR hH₁ ε x) +
        ε * H₁ (oscFreeCanonicalInv hR hH₁ ε x) -
        (oscFreeH0 x + ε * oscFreeZ1 H₁ x + ε ^ 2 * oscFreeZ2 H₁ x) from funext fun ε ↦ by
    rw [kgwRealHam_galerkinRealEmbed hφ, Complex.ofReal_re]]
  exact oscFree_normalForm_order_two_isBigO hR hH₁ (galerkinKGWH1_noFreePCLM φ)
    (galerkinKGWH1_quadFreeQ φ) hx

end GalerkinKGW

end Papers.arxiv_2504_20576
