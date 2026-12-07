module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Burman, Peter Hansbo, Mats G. Larson,
   "Hybridized Augmented Lagrangian Methods for Contact Problems", arXiv:2501.16882 (v1),
   https://arxiv.org/abs/2501.16882. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_16882.ContactWitnesses
public import Papers.arxiv_2501_16882.InterfaceModels

/-!
# Sharp Threshold and Kernel Counterexamples for Hybridized Nitsche Contact

This module establishes two sharp counterexamples on the concrete two-dimensional conforming `P₁`
elastic contact system from `ContactWitnesses.lean`, proved under standard Lean axioms:

1. **Sharp threshold counterexample at `γ₀ = C₁ > 0`**:
   `exists_small_gamma0_ray_nonunique_and_unbounded` and `hertz_small_gamma0_ray_counterexample`
   prove that when `γ₀ = C₁ > 0` (violating only the strict inequality `C₁ < γ₀` while
   satisfying every coercivity, symmetry, and discrete inverse-inequality hypothesis), the
   tensile Poisson ray `u_h(b) = (0, (0, b y), 0)` (`b ≥ 0`) yields infinitely many distinct
   discrete solutions with arbitrarily large elastic energy while the discrete dual/initial-stress
   norm vanishes, violating uniqueness, discrete stability, and any best-approximation estimate
   against `u = 0`.
2. **Case 1 tangential hybrid kernel counterexample for arbitrary `γ₀ > C₁`**:
   `exists_case1_tangential_hybrid_nonunique` and `hertz_case1_tangential_hybrid_counterexample`
   prove that on the full `ℝ²`-valued constant hybrid space `constContactVecSubmodule` in
   `HybridCase.case1` (`a₀ = 0`, `l₀ = 0`, `mode 0 = .equality`), a discrete solution exists for
   every `γ₀ > C₁`, and every nonzero tangential hybrid shift `τ • (0, 1)` produces a distinct
   discrete solution because the normal jump operator annihilates tangential hybrid components.

## Main declarations

* Small-`γ₀` ray counterexample: `tensileRayDisp`, `tensileRayDisp_def`,
  `tensileRayDisp_mem_discrete`, `tensileRayDisp_injective`,
  `exists_small_gamma0_ray_nonunique_and_unbounded`, `hertz_small_gamma0_ray_counterexample`.
* Case 1 tangential hybrid kernel counterexample: `vecHybridJump`, `coeFn_vecHybridJump`,
  `vecHybridJump_constContactVecLp`, `vecHybridJump_tangential_eq_zero`,
  `tangentialHybridShift`, `tangentialHybridShift_def`, `tangentialHybridShift_mem_discrete`,
  `tangentialHybridShift_ne_zero`, `exists_case1_tangential_hybrid_nonunique`,
  `hertz_case1_tangential_hybrid_counterexample`.

## Source correspondence

Corresponds to `contact-hybrid-arXiv.tex` (`arXiv:2501.16882v1`)
and `README.md#formalization-notes`:
* Section 3.2 (Proposition 3.1, Theorem 3.1, lines 441--588):
  `exists_small_gamma0_ray_nonunique_and_unbounded`, `hertz_small_gamma0_ray_counterexample`,
  `exists_case1_tangential_hybrid_nonunique`, `hertz_case1_tangential_hybrid_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_16882

open Filter Function MeasureTheory Metric Module Set Submodule WithLp
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

local notation "Euc2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Sharp Threshold Counterexample at `γ₀ = C₁ > 0` -/

/-- Vertical tensile Poisson ray `(0, clampedBodyEquiv 0 (0, b), 0)` in
`ProductDisp V₀ ClampedBodySpace`. -/
@[expose]
def tensileRayDisp {V₀ : Type*} [NormedAddCommGroup V₀] (b : ℝ) :
    ProductDisp V₀ ClampedBodySpace :=
  mkProductDisp 0 (fun i ↦ Fin.cases (clampedBodyEquiv 0 (0, b)) (fun _ ↦ 0) i)

/-- Definitional unfolding of `tensileRayDisp`. -/
theorem tensileRayDisp_def {V₀ : Type*} [NormedAddCommGroup V₀] (b : ℝ) :
    tensileRayDisp (V₀ := V₀) b =
      mkProductDisp 0 (fun i ↦ Fin.cases (clampedBodyEquiv 0 (0, b)) (fun _ ↦ 0) i) := rfl

/-- First body component of `tensileRayDisp b` at index `0`. -/
@[simp, grind =]
theorem tensileRayDisp_snd_zero {V₀ : Type*} [NormedAddCommGroup V₀]
    (b : ℝ) : (tensileRayDisp (V₀ := V₀) b).snd 0 = clampedBodyEquiv 0 (0, b) := rfl

/-- Second body component of `tensileRayDisp b` vanishes at index `1`. -/
@[simp, grind =]
theorem tensileRayDisp_snd_one {V₀ : Type*} [NormedAddCommGroup V₀]
    (b : ℝ) : (tensileRayDisp (V₀ := V₀) b).snd 1 = 0 := rfl

/-- Hybrid component of `tensileRayDisp b` vanishes. -/
@[simp, grind =]
theorem tensileRayDisp_fst {V₀ : Type*} [NormedAddCommGroup V₀]
    (b : ℝ) : (tensileRayDisp (V₀ := V₀) b).fst = 0 := rfl

/-- Membership of `tensileRayDisp b` in `discreteProductSubmodule Vh₀ (fun _ ↦ ⊤)`. -/
theorem tensileRayDisp_mem_discrete {V₀ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    (Vh₀ : Submodule ℝ V₀) (b : ℝ) :
    tensileRayDisp b ∈ discreteProductSubmodule Vh₀ (fun _ : Fin 2 ↦ (⊤ : Submodule ℝ _)) :=
  ⟨Vh₀.zero_mem, fun _ ↦ Submodule.mem_top⟩

/-- Injectivity of `tensileRayDisp` in the ray amplitude `b : ℝ`. -/
theorem tensileRayDisp_injective {V₀ : Type*} [NormedAddCommGroup V₀] :
    Function.Injective (tensileRayDisp (V₀ := V₀)) := by
  intro b₁ b₂ h
  have hsnd := congrArg (fun u : ProductDisp V₀ ClampedBodySpace ↦ (clampedBodyEquiv 0).symm
    (u.snd 0)) h
  simpa using hsnd

private theorem tensileRayDisp_is_discrete_solution {lam μ : Fin 2 → ℝ}
    (hlam : ∀ i, 0 < lam i) (hμ : ∀ i, 0 < μ i)
    (hdom : 2 * Real.sqrt 2 * (lam 1) ^ 2 / (lam 1 + 2 * μ 1) ≤
      2 * Real.sqrt 2 * (lam 0) ^ 2 / (lam 0 + 2 * μ 0))
    {b : ℝ} (hb : 0 ≤ b) :
    let Wh := discreteProductSubmodule constContactSubmodule
      (fun _ : Fin 2 ↦ (⊤ : Submodule ℝ (ClampedBodySpace _)))
    tensileRayDisp b ∈ Wh ∧
      (∀ i : Fin 2,
        jumpDisp contactMeasureFam scalarHybridJump contactBodyJump i
          (tensileRayDisp (V₀ := Lp ℝ 2 μContact) b) = 0) ∧
      (∀ i : Fin 2,
        nitscheStressOp contactMeasureFam (contactBodyNormalStress lam μ) scalarHybridJump
          contactBodyJump (fun _ ↦ 0) (sharpInverseConst lam μ) contactMeshSize
          (fun _ ↦ .inequality) i (tensileRayDisp b) = 0) ∧
      (∀ v ∈ Wh,
        formA contactMeasureFam .case2 (scalarHybridBilin (min (μ 0) (μ 1)))
            (contactBodyBilin lam μ) (contactBodyNormalStress lam μ) scalarHybridJump
            contactBodyJump (fun _ ↦ 0) (sharpInverseConst lam μ) contactMeshSize
            (fun _ ↦ .inequality) (tensileRayDisp b) v =
          formL (0 : StrongDual ℝ (Lp ℝ 2 μContact)) 0 v) ∧
      IsMinOn (augmentedLagrangian contactMeasureFam .case2
          (scalarHybridBilin (min (μ 0) (μ 1))) (contactBodyBilin lam μ) 0 0
          (contactBodyNormalStress lam μ) scalarHybridJump contactBodyJump (fun _ ↦ 0)
          (sharpInverseConst lam μ) contactMeshSize (fun _ ↦ .inequality))
        (Wh : Set (ProductDisp (Lp ℝ 2 μContact) ClampedBodySpace)) (tensileRayDisp b) ∧
      activeEnergyNormSq .case2 (scalarHybridBilin (min (μ 0) (μ 1))) (contactBodyBilin lam μ)
          (tensileRayDisp b) =
        (1 / 2 : ℝ) * (lam 0 + 2 * μ 0) * b ^ 2 := by
  intro Wh
  set Vh : ∀ i : Fin 2, Submodule ℝ (ClampedBodySpace i) := fun _ ↦ ⊤
  set α_coer := min (μ 0) (μ 1)
  set a₀ := scalarHybridBilin α_coer
  set aBody := contactBodyBilin lam μ
  set σn := contactBodyNormalStress lam μ
  set mode : Fin 2 → ConstraintMode := fun _ ↦ .inequality
  set ρ : Fin 2 → Lp ℝ 2 μContact := fun _ ↦ 0
  set γ₀ := sharpInverseConst lam μ
  have hmod_pos : ∀ i, 0 < lam i + 2 * μ i := fun i ↦ by linarith [hlam i, hμ i]
  have hγ_eq : γ₀ = 2 * Real.sqrt 2 * (lam 0) ^ 2 / (lam 0 + 2 * μ 0) := max_eq_left hdom
  have hγ_pos : 0 < γ₀ := sharpInverseConst_pos (hlam 0) (hmod_pos 0)
  have hα_pos : 0 < α_coer := lt_min (hμ 0) (hμ 1)
  have ha₀_nn : ∀ v₀ : Lp ℝ 2 μContact, 0 ≤ a₀ v₀ v₀ := fun v₀ ↦
    le_trans (mul_nonneg hα_pos.le (sq_nonneg _)) ((scalarHybridBilin_self α_coer v₀).ge)
  have haBody_nn : ∀ i (w : ClampedBodySpace i), 0 ≤ aBody i w w := fun i w ↦
    le_trans (mul_nonneg hα_pos.le (sq_nonneg _))
      (contactBodyBilin_coercive (fun j ↦ (hlam j).le) hμ i w)
  have hinv : ∀ w ∈ Wh,
      stressSeminormSq contactMeasureFam σn γ₀ contactMeshSize w ≤
        γ₀ * γ₀⁻¹ * activeEnergyNormSq .case2 a₀ aBody w := fun w _ ↦
    stressSeminormSq_le_sharpInverseConst .case2 a₀ hγ_pos (fun i ↦ (hμ i).le) hmod_pos
      (fun _ ↦ ha₀_nn) w
  have hmem : tensileRayDisp b ∈ Wh := tensileRayDisp_mem_discrete constContactSubmodule b
  have hjump : ∀ i : Fin 2,
      jumpDisp contactMeasureFam scalarHybridJump contactBodyJump i
        (tensileRayDisp (V₀ := Lp ℝ 2 μContact) b) = 0 := by
    intro i
    rw [jumpDisp_def, tensileRayDisp_fst, map_zero, zero_sub, neg_eq_zero]
    fin_cases i
    · simp [tensileRayDisp_snd_zero]
    · simp [tensileRayDisp_snd_one]
  have hstress : ∀ i : Fin 2,
      nitscheStressOp contactMeasureFam σn scalarHybridJump contactBodyJump ρ γ₀
        contactMeshSize mode i (tensileRayDisp b) = 0 := by
    intro i
    rw [nitscheStressOp_def, nitscheNormalStress_def, hjump i]
    dsimp only [ρ, mode]
    rw [sub_zero, smul_zero, sub_zero]
    fin_cases i
    · have hs0 : σn 0 ((tensileRayDisp (V₀ := Lp ℝ 2 μContact) b).snd 0) =
          constContactLp (lam 0 * b) := by
        change contactBodyNormalStress lam μ 0 (clampedBodyEquiv 0 (0, b)) = _
        exact contactBodyNormalStress_clampedBodyEquiv lam μ 0 (0, b)
      change lpConstraintOp .inequality (σn 0 ((tensileRayDisp b).snd 0)) = 0
      rw [hs0]
      refine Lp.ext ?_
      filter_upwards [coeFn_lpConstraintOp .inequality (constContactLp (lam 0 * b)),
        coeFn_constContactLp (lam 0 * b), Lp.coeFn_zero ℝ 2 μContact] with z h1 h2 h3
      rw [h1, h2, h3, Pi.zero_apply, constraintOp_inequality,
        negPart_of_nonneg (mul_nonneg (hlam 0).le hb)]
    · have hs1 : σn 1 ((tensileRayDisp (V₀ := Lp ℝ 2 μContact) b).snd 1) = 0 := by
        change contactBodyNormalStress lam μ 1 0 = 0; exact map_zero _
      change lpConstraintOp .inequality (σn 1 ((tensileRayDisp b).snd 1)) = 0
      rw [hs1]; simp
  have hformB : ∀ w : ProductDisp (Lp ℝ 2 μContact) ClampedBodySpace,
      formB contactMeasureFam σn scalarHybridJump contactBodyJump ρ γ₀ contactMeshSize mode
        (tensileRayDisp b) w = 0 := fun w ↦ by
    rw [formB_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [formBi_def, hstress i, inner_zero_left, mul_zero]
  have hac_eq : ∀ w : ProductDisp (Lp ℝ 2 μContact) ClampedBodySpace,
      activeFormA .case2 a₀ aBody (tensileRayDisp b) w =
        formC contactMeasureFam σn γ₀ contactMeshSize (tensileRayDisp b) w := fun w ↦ by
    let pw := (clampedBodyEquiv 0).symm (w.snd 0)
    have hw0 : w.snd 0 = clampedBodyEquiv 0 pw := ((clampedBodyEquiv 0).apply_symm_apply _).symm
    rw [activeFormA_case2, Fin.sum_univ_two, formC_def, Fin.sum_univ_two, formCi_def, formCi_def,
      tensileRayDisp_fst, map_zero, zero_apply, zero_add,
      tensileRayDisp_snd_zero, tensileRayDisp_snd_one, map_zero, zero_apply,
      add_zero, map_zero, inner_zero_left, mul_zero, add_zero, hw0]
    dsimp only [aBody, σn]
    rw [contactBodyBilin_clampedBodyEquiv, contactBodyNormalStress_clampedBodyEquiv,
      contactBodyNormalStress_clampedBodyEquiv, contactMeshSize_apply, inner_constContactLp,
      hγ_eq]
    have hlam0_ne : lam 0 ≠ 0 := (hlam 0).ne'
    have hmod0_ne : lam 0 + 2 * μ 0 ≠ 0 := (hmod_pos 0).ne'
    have hsqrt_ne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hlam0_ne, hmod0_ne, hsqrt_ne]
    ring
  have hsol : ∀ v ∈ Wh,
      formA contactMeasureFam .case2 a₀ aBody σn scalarHybridJump contactBodyJump ρ γ₀
          contactMeshSize mode (tensileRayDisp b) v =
        formL (0 : StrongDual ℝ (Lp ℝ 2 μContact)) 0 v := fun v _ ↦ by
    rw [formA_def, hformB v, add_zero, hac_eq v, sub_self, formL_def]
    simp
  have hmin : IsMinOn (augmentedLagrangian contactMeasureFam .case2 a₀ aBody 0 0 σn
      scalarHybridJump contactBodyJump ρ γ₀ contactMeshSize mode)
      (Wh : Set (ProductDisp (Lp ℝ 2 μContact) ClampedBodySpace)) (tensileRayDisp b) :=
    (isMinOn_augmentedLagrangian_iff_forall_formA_eq contactMeasureFam .case2 a₀ aBody 0 0
      constContactSubmodule Vh σn scalarHybridJump contactBodyJump ρ hγ_pos contactMeshSize_pos
      mode (fun _ ↦ scalarHybridBilin_symm α_coer) (fun _ ↦ ha₀_nn)
      (contactBodyBilin_symm lam μ) haBody_nn le_rfl hinv hmem).mpr hsol
  have henergy : activeEnergyNormSq .case2 a₀ aBody (tensileRayDisp b) =
      (1 / 2 : ℝ) * (lam 0 + 2 * μ 0) * b ^ 2 := by
    rw [activeEnergyNormSq_def, activeFormA_case2, Fin.sum_univ_two, tensileRayDisp_fst,
      tensileRayDisp_snd_zero, tensileRayDisp_snd_one]
    simp only [map_zero, zero_add, add_zero, aBody, contactBodyBilin_clampedBodyEquiv]
    ring
  exact ⟨hmem, hjump, hstress, hsol, hmin, henergy⟩

/-- Sharp threshold counterexample at `γ₀ = C₁ > 0`: for any positive Lamé parameters `(lam, μ)`
with `2 * √2 * (lam 1)² / (lam 1 + 2 * μ 1) ≤ 2 * √2 * (lam 0)² / (lam 0 + 2 * μ 0)`, setting
`γ₀ := sharpInverseConst lam μ = 2 * √2 * (lam 0)² / (lam 0 + 2 * μ 0) > 0` satisfies every
coercivity, symmetry, and inverse-inequality hypothesis (`C₁ = γ₀`, violating only `C₁ < γ₀`),
yet the ray `tensileRayDisp b` (`b ≥ 0`) yields infinitely many distinct discrete solutions for
zero loads and zero initial gap with arbitrarily large elastic energy, violating uniqueness,
discrete stability, and any best-approximation inequality against the exact solution `u = 0`. -/
theorem exists_small_gamma0_ray_nonunique_and_unbounded {lam μ : Fin 2 → ℝ}
    (hlam : ∀ i, 0 < lam i) (hμ : ∀ i, 0 < μ i)
    (hdom : 2 * Real.sqrt 2 * (lam 1) ^ 2 / (lam 1 + 2 * μ 1) ≤
      2 * Real.sqrt 2 * (lam 0) ^ 2 / (lam 0 + 2 * μ 0)) :
    let Vh : ∀ i : Fin 2, Submodule ℝ (ClampedBodySpace i) := fun _ ↦ ⊤
    let Wh := discreteProductSubmodule constContactSubmodule Vh
    let α_coer := min (μ 0) (μ 1)
    let a₀ := scalarHybridBilin α_coer
    let aBody := contactBodyBilin lam μ
    let σn := contactBodyNormalStress lam μ
    let mode : Fin 2 → ConstraintMode := fun _ ↦ .inequality
    let ρ : Fin 2 → Lp ℝ 2 μContact := fun _ ↦ 0
    let γ₀ := sharpInverseConst lam μ
    0 < γ₀ ∧ 0 < α_coer ∧
      (∀ v₀ : Lp ℝ 2 μContact, α_coer * ‖v₀‖ ^ 2 ≤ a₀ v₀ v₀) ∧
      (∀ i (w : ClampedBodySpace i), α_coer * ‖w‖ ^ 2 ≤ aBody i w w) ∧
      (∀ w ∈ Wh,
        stressSeminormSq contactMeasureFam σn γ₀ contactMeshSize w ≤
          γ₀ * γ₀⁻¹ * activeEnergyNormSq .case2 a₀ aBody w) ∧
      (∀ b : ℝ, 0 ≤ b →
        tensileRayDisp b ∈ Wh ∧
          (∀ i : Fin 2,
            jumpDisp contactMeasureFam scalarHybridJump contactBodyJump i
              (tensileRayDisp (V₀ := Lp ℝ 2 μContact) b) = 0) ∧
          (∀ i : Fin 2,
            nitscheStressOp contactMeasureFam σn scalarHybridJump contactBodyJump ρ γ₀
              contactMeshSize mode i (tensileRayDisp b) = 0) ∧
          (∀ v ∈ Wh,
            formA contactMeasureFam .case2 a₀ aBody σn scalarHybridJump contactBodyJump ρ γ₀
                contactMeshSize mode (tensileRayDisp b) v =
              formL (0 : StrongDual ℝ (Lp ℝ 2 μContact)) 0 v) ∧
          IsMinOn (augmentedLagrangian contactMeasureFam .case2 a₀ aBody 0 0 σn scalarHybridJump
              contactBodyJump ρ γ₀ contactMeshSize mode)
            (Wh : Set (ProductDisp (Lp ℝ 2 μContact) ClampedBodySpace)) (tensileRayDisp b) ∧
          activeEnergyNormSq .case2 a₀ aBody (tensileRayDisp b) =
            (1 / 2 : ℝ) * (lam 0 + 2 * μ 0) * b ^ 2) ∧
      (∀ b₁ b₂ : ℝ, b₁ ≠ b₂ →
        tensileRayDisp (V₀ := Lp ℝ 2 μContact) b₁ ≠ tensileRayDisp b₂) ∧
      (activeDualNormSq .case2 (0 : StrongDual ℝ (Lp ℝ 2 μContact))
          (0 : ∀ i : Fin 2, StrongDual ℝ (ClampedBodySpace i)) +
        ∑ i : Fin 2,
          γ₀⁻¹ * contactMeshSize i *
            ‖nitscheStressOp contactMeasureFam σn scalarHybridJump contactBodyJump ρ γ₀
              contactMeshSize mode i (0 : ProductDisp (Lp ℝ 2 μContact) ClampedBodySpace)‖ ^ 2 =
          0) ∧
      (∀ M : ℝ, ∃ b : ℝ, 0 ≤ b ∧
        (∀ v ∈ Wh,
          formA contactMeasureFam .case2 a₀ aBody σn scalarHybridJump contactBodyJump ρ γ₀
              contactMeshSize mode (tensileRayDisp b) v =
            formL (0 : StrongDual ℝ (Lp ℝ 2 μContact)) 0 v) ∧
        M < activeEnergyNormSq .case2 a₀ aBody (tensileRayDisp b)) ∧
      (¬ ∃ C_best : ℝ, ∀ b : ℝ, 0 ≤ b →
        activeEnergyNormSq .case2 a₀ aBody
            ((0 : ProductDisp (Lp ℝ 2 μContact) ClampedBodySpace) - tensileRayDisp b) +
          ∑ i : Fin 2,
            γ₀⁻¹ * meshBoundaryNormSq (contactMeshSize i) (-(1 / 2))
              (nitscheStressOp contactMeasureFam σn scalarHybridJump contactBodyJump ρ γ₀
                  contactMeshSize mode i 0 -
                nitscheStressOp contactMeasureFam σn scalarHybridJump contactBodyJump ρ γ₀
                  contactMeshSize mode i (tensileRayDisp b)) ≤
        C_best *
          ((1 + γ₀⁻¹) * activeEnergyNormSq .case2 a₀ aBody
              ((0 : ProductDisp (Lp ℝ 2 μContact) ClampedBodySpace) - 0) +
            ∑ i : Fin 2,
              (γ₀⁻¹ * meshBoundaryNormSq (contactMeshSize i) (-(1 / 2))
                  (σn i (((0 : ProductDisp (Lp ℝ 2 μContact) ClampedBodySpace) - 0).snd i)) +
                γ₀ * meshBoundaryNormSq (contactMeshSize i) (1 / 2)
                  (jumpDisp contactMeasureFam scalarHybridJump contactBodyJump i
                    ((0 : ProductDisp (Lp ℝ 2 μContact) ClampedBodySpace) - 0))))) := by
  intro Vh Wh α_coer a₀ aBody σn mode ρ γ₀
  have hmod_pos : ∀ i, 0 < lam i + 2 * μ i := fun i ↦ by linarith [hlam i, hμ i]
  have hγ_pos : 0 < γ₀ := sharpInverseConst_pos (hlam 0) (hmod_pos 0)
  have hα_pos : 0 < α_coer := lt_min (hμ 0) (hμ 1)
  have ha₀_coer : ∀ v₀ : Lp ℝ 2 μContact, α_coer * ‖v₀‖ ^ 2 ≤ a₀ v₀ v₀ := fun v₀ ↦
    (scalarHybridBilin_self α_coer v₀).ge
  have ha₀_nn : ∀ v₀ : Lp ℝ 2 μContact, 0 ≤ a₀ v₀ v₀ := fun v₀ ↦
    le_trans (mul_nonneg hα_pos.le (sq_nonneg _)) (ha₀_coer v₀)
  have haBody_coer : ∀ i (w : ClampedBodySpace i), α_coer * ‖w‖ ^ 2 ≤ aBody i w w :=
    contactBodyBilin_coercive (fun i ↦ (hlam i).le) hμ
  have hinv : ∀ w ∈ Wh,
      stressSeminormSq contactMeasureFam σn γ₀ contactMeshSize w ≤
        γ₀ * γ₀⁻¹ * activeEnergyNormSq .case2 a₀ aBody w := fun w _ ↦
    stressSeminormSq_le_sharpInverseConst .case2 a₀ hγ_pos (fun i ↦ (hμ i).le) hmod_pos
      (fun _ ↦ ha₀_nn) w
  have hray := fun b (hb : 0 ≤ b) ↦ tensileRayDisp_is_discrete_solution hlam hμ hdom hb
  have hS0 : ∀ i : Fin 2,
      nitscheStressOp contactMeasureFam σn scalarHybridJump contactBodyJump ρ γ₀ contactMeshSize
        mode i (0 : ProductDisp (Lp ℝ 2 μContact) ClampedBodySpace) = 0 := by
    intro i
    have h0 := (hray 0 le_rfl).2.2.1 i
    have htr : tensileRayDisp (V₀ := Lp ℝ 2 μContact) 0 = 0 := by
      refine productDisp_ext rfl fun j ↦ ?_
      fin_cases j
      · change clampedBodyEquiv 0 (0 : ℝ × ℝ) = 0
        exact (clampedBodyEquiv 0).map_zero
      · rfl
    rwa [htr] at h0
  refine ⟨hγ_pos, hα_pos, ha₀_coer, haBody_coer, hinv, hray,
    fun b₁ b₂ hne h ↦ hne (tensileRayDisp_injective h), ?_, ?_, ?_⟩
  · simp [activeDualNormSq_def, hS0]
  · intro M
    let b : ℝ := max 1 (Real.sqrt (2 * (max M 0 + 1) / (lam 0 + 2 * μ 0)))
    have hb_nn : 0 ≤ b := le_trans zero_le_one (le_max_left _ _)
    obtain ⟨_, _, _, hsol_b, _, henergy_b⟩ := hray b hb_nn
    refine ⟨b, hb_nn, hsol_b, ?_⟩
    rw [henergy_b]
    have hsq_ge : 2 * (max M 0 + 1) / (lam 0 + 2 * μ 0) ≤ b ^ 2 := by
      have hr_nn : 0 ≤ 2 * (max M 0 + 1) / (lam 0 + 2 * μ 0) :=
        div_nonneg (by linarith [le_max_right M 0]) (hmod_pos 0).le
      have hle : Real.sqrt (2 * (max M 0 + 1) / (lam 0 + 2 * μ 0)) ≤ b := le_max_right _ _
      exact (Real.sq_sqrt hr_nn).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2)
    have hcoeff_nn : 0 ≤ (1 / 2 : ℝ) * (lam 0 + 2 * μ 0) :=
      mul_nonneg (by norm_num) (hmod_pos 0).le
    have hmul := mul_le_mul_of_nonneg_left hsq_ge hcoeff_nn
    have hcancel : (1 / 2 : ℝ) * (lam 0 + 2 * μ 0) *
        (2 * (max M 0 + 1) / (lam 0 + 2 * μ 0)) = max M 0 + 1 := by
      field_simp [(hmod_pos 0).ne']
    rw [hcancel] at hmul
    linarith [le_max_left M 0]
  · rintro ⟨C_best, hC_best⟩
    have h1 := hC_best 1 zero_le_one
    obtain ⟨_, _, hstress1, _, _, henergy1⟩ := hray 1 zero_le_one
    have hjump0 : ∀ i : Fin 2,
        jumpDisp contactMeasureFam scalarHybridJump contactBodyJump i
          (0 : ProductDisp (Lp ℝ 2 μContact) ClampedBodySpace) = 0 := fun i ↦ by
      rw [jumpDisp_def]; simp
    have hrhs0 :
        (1 + γ₀⁻¹) * activeEnergyNormSq .case2 a₀ aBody
            ((0 : ProductDisp (Lp ℝ 2 μContact) ClampedBodySpace) - 0) +
          ∑ i : Fin 2,
            (γ₀⁻¹ * meshBoundaryNormSq (contactMeshSize i) (-(1 / 2))
                (σn i (((0 : ProductDisp (Lp ℝ 2 μContact) ClampedBodySpace) - 0).snd i)) +
              γ₀ * meshBoundaryNormSq (contactMeshSize i) (1 / 2)
                (jumpDisp contactMeasureFam scalarHybridJump contactBodyJump i
                  ((0 : ProductDisp (Lp ℝ 2 μContact) ClampedBodySpace) - 0))) = 0 := by
      simp [activeEnergyNormSq_def, hjump0]
    have hlhs :
        activeEnergyNormSq .case2 a₀ aBody
            ((0 : ProductDisp (Lp ℝ 2 μContact) ClampedBodySpace) - tensileRayDisp 1) +
          ∑ i : Fin 2,
            γ₀⁻¹ * meshBoundaryNormSq (contactMeshSize i) (-(1 / 2))
              (nitscheStressOp contactMeasureFam σn scalarHybridJump contactBodyJump ρ γ₀
                  contactMeshSize mode i 0 -
                nitscheStressOp contactMeasureFam σn scalarHybridJump contactBodyJump ρ γ₀
                  contactMeshSize mode i (tensileRayDisp 1)) =
        (1 / 2 : ℝ) * (lam 0 + 2 * μ 0) := by
      rw [zero_sub, activeEnergyNormSq_neg, henergy1]
      simp [σn, ρ, γ₀, mode, hS0, hstress1]
    rw [hrhs0, mul_zero, hlhs] at h1
    linarith [hmod_pos 0]

/-- Concrete specialization of `exists_small_gamma0_ray_nonunique_and_unbounded` to symmetric
plane-strain Hertz `(E, ν) = (2000, 0.3)` elastic bodies. -/
theorem hertz_small_gamma0_ray_counterexample :
    let lam : Fin 2 → ℝ := fun _ ↦ hertzSphereLambda
    let μ : Fin 2 → ℝ := fun _ ↦ hertzSphereMu
    let Wh := discreteProductSubmodule constContactSubmodule
      (fun _ : Fin 2 ↦ (⊤ : Submodule ℝ (ClampedBodySpace _)))
    let α_coer := min (μ 0) (μ 1)
    let a₀ := scalarHybridBilin α_coer
    let aBody := contactBodyBilin lam μ
    let σn := contactBodyNormalStress lam μ
    let mode : Fin 2 → ConstraintMode := fun _ ↦ .inequality
    let ρ : Fin 2 → Lp ℝ 2 μContact := fun _ ↦ 0
    let γ₀ := sharpInverseConst lam μ
    0 < γ₀ ∧
      (∀ w ∈ Wh,
        stressSeminormSq contactMeasureFam σn γ₀ contactMeshSize w ≤
          γ₀ * γ₀⁻¹ * activeEnergyNormSq .case2 a₀ aBody w) ∧
      (∀ b : ℝ, 0 ≤ b →
        tensileRayDisp b ∈ Wh ∧
          (∀ v ∈ Wh,
            formA contactMeasureFam .case2 a₀ aBody σn scalarHybridJump contactBodyJump ρ γ₀
                contactMeshSize mode (tensileRayDisp b) v =
              formL (0 : StrongDual ℝ (Lp ℝ 2 μContact)) 0 v) ∧
          activeEnergyNormSq .case2 a₀ aBody (tensileRayDisp b) =
            (1 / 2 : ℝ) * (lam 0 + 2 * μ 0) * b ^ 2) := by
  let lam : Fin 2 → ℝ := fun _ ↦ hertzSphereLambda
  let μ : Fin 2 → ℝ := fun _ ↦ hertzSphereMu
  have hlam : ∀ i : Fin 2, 0 < lam i := fun _ ↦ hertzSphereLambda_pos
  have hμ : ∀ i : Fin 2, 0 < μ i := fun _ ↦ hertzSphereMu_pos
  obtain ⟨hγ, _, _, _, hinv, hray, _⟩ :=
    exists_small_gamma0_ray_nonunique_and_unbounded hlam hμ le_rfl
  exact ⟨hγ, hinv, fun b hb ↦ ⟨(hray b hb).1, (hray b hb).2.2.2.1, (hray b hb).2.2.2.2.2⟩⟩

/-! ### 2. Case 1 Tangential Hybrid Kernel Counterexample for Arbitrary `γ₀ > C₁` -/

/-- Full `ℝ²`-valued hybrid jump operator `Lp Euc2 2 μContact →L[ℝ] Lp ℝ 2 μContact` projecting
`u₀` onto `interfaceNormalToBody i` (`(1, 0)` at `0`, `(-1, 0)` at `1`). -/
@[expose]
def vecHybridJump (i : Fin 2) : Lp Euc2 2 μContact →L[ℝ] Lp ℝ 2 μContact :=
  (innerSL ℝ (interfaceNormalToBody i)).compLpL 2 μContact

/-- Almost-everywhere evaluation of `vecHybridJump i u₀`. -/
theorem coeFn_vecHybridJump (i : Fin 2) (u₀ : Lp Euc2 2 μContact) :
    vecHybridJump i u₀ =ᵐ[μContact] fun x ↦ inner ℝ (interfaceNormalToBody i) (u₀ x) :=
  (innerSL ℝ (interfaceNormalToBody i)).coeFn_compLpL u₀

/-- Evaluation of `vecHybridJump` on constant `ℝ²` hybrid fields. -/
theorem vecHybridJump_constContactVecLp (i : Fin 2) (w : Euc2) :
    vecHybridJump i (constContactVecLp w) =
      constContactLp (inner ℝ (interfaceNormalToBody i) w) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_vecHybridJump i (constContactVecLp w), coeFn_constContactVecLp w,
    coeFn_constContactLp (inner ℝ (interfaceNormalToBody i) w)] with x hx₁ hx₂ hx₃
  rw [hx₁, hx₂, hx₃]

/-- Tangential hybrid vector `(0, 1)` lies in the kernel of `vecHybridJump i` for both bodies. -/
@[simp, grind =]
theorem vecHybridJump_tangential_eq_zero (i : Fin 2) :
    vecHybridJump i (constContactVecLp (WithLp.toLp 2 ![0, 1])) = 0 := by
  rw [vecHybridJump_constContactVecLp]
  have hin : inner ℝ (interfaceNormalToBody i) (WithLp.toLp 2 ![0, 1]) = 0 := by
    fin_cases i
    · change inner ℝ (interfaceNormalToBody 0) (WithLp.toLp 2 ![0, 1]) = 0
      rw [interfaceNormalToBody_apply.1, PiLp.inner_apply, Fin.sum_univ_two]; simp
    · change inner ℝ (interfaceNormalToBody 1) (WithLp.toLp 2 ![0, 1]) = 0
      rw [interfaceNormalToBody_apply.2, PiLp.inner_apply, Fin.sum_univ_two]; simp
  rw [hin, map_zero]

/-- Purely tangential hybrid displacement shift `(τ • constContactVecLp (0, 1), 0)` in
`ProductDisp (Lp Euc2 2 μContact) ClampedBodySpace`. -/
@[expose]
def tangentialHybridShift (τ : ℝ) : ProductDisp (Lp Euc2 2 μContact) ClampedBodySpace :=
  mkProductDisp (τ • constContactVecLp (WithLp.toLp 2 ![0, 1])) 0

/-- Definitional unfolding of `tangentialHybridShift`. -/
theorem tangentialHybridShift_def (τ : ℝ) :
    tangentialHybridShift τ =
      mkProductDisp (τ • constContactVecLp (WithLp.toLp 2 ![0, 1])) 0 := rfl

/-- Membership of `tangentialHybridShift τ` in
`discreteProductSubmodule constContactVecSubmodule (fun _ ↦ ⊤)`. -/
theorem tangentialHybridShift_mem_discrete (τ : ℝ) :
    tangentialHybridShift τ ∈
      discreteProductSubmodule constContactVecSubmodule
        (fun _ : Fin 2 ↦ (⊤ : Submodule ℝ (ClampedBodySpace _))) :=
  ⟨constContactVecSubmodule.smul_mem τ ⟨WithLp.toLp 2 ![0, 1], rfl⟩, fun _ ↦ Submodule.mem_top⟩

/-- `tangentialHybridShift τ` is nonzero whenever `τ ≠ 0`. -/
theorem tangentialHybridShift_ne_zero {τ : ℝ} (hτ : τ ≠ 0) :
    tangentialHybridShift τ ≠ 0 := by
  intro h0
  have hfst := congrArg (fun u : ProductDisp (Lp Euc2 2 μContact) ClampedBodySpace ↦ ‖u.fst‖) h0
  simp only [tangentialHybridShift_def, mkProductDisp_fst, WithLp.zero_fst, norm_zero, norm_smul,
    Real.norm_eq_abs, norm_constContactVecLp] at hfst
  have he1 : ‖(WithLp.toLp 2 ![(0 : ℝ), 1] : Euc2)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  rw [he1, mul_one, abs_eq_zero] at hfst
  exact hτ hfst

private theorem tangentialHybridShift_formA_invariant (lam μ : Fin 2 → ℝ)
    (lBody : ∀ i : Fin 2, StrongDual ℝ (ClampedBodySpace i))
    (ρ : ∀ _ : Fin 2, Lp ℝ 2 μContact) (mode : Fin 2 → ConstraintMode) (γ₀ : ℝ) :
    let aBody := contactBodyBilin lam μ
    let σn := contactBodyNormalStress lam μ
    (∀ (u : ProductDisp (Lp Euc2 2 μContact) ClampedBodySpace) (τ : ℝ),
      formA contactMeasureFam .case1 0 aBody σn vecHybridJump contactBodyJump ρ γ₀ contactMeshSize
          mode u (tangentialHybridShift τ) =
        formL (0 : StrongDual ℝ (Lp Euc2 2 μContact)) lBody (tangentialHybridShift τ)) ∧
      (∀ (u v : ProductDisp (Lp Euc2 2 μContact) ClampedBodySpace) (τ : ℝ),
        formA contactMeasureFam .case1 0 aBody σn vecHybridJump contactBodyJump ρ γ₀
            contactMeshSize mode (u + tangentialHybridShift τ) v =
          formA contactMeasureFam .case1 0 aBody σn vecHybridJump contactBodyJump ρ γ₀
            contactMeshSize mode u v) := by
  intro aBody σn
  have hjump_shift : ∀ (τ : ℝ) (i : Fin 2),
      jumpDisp contactMeasureFam vecHybridJump contactBodyJump i (tangentialHybridShift τ) = 0 := by
    intro τ i
    rw [jumpDisp_def, tangentialHybridShift_def, mkProductDisp_fst, mkProductDisp_snd,
      Pi.zero_apply, map_zero, sub_zero, map_smul, vecHybridJump_tangential_eq_zero, smul_zero]
  have hderiv_shift : ∀ (τ : ℝ) (i : Fin 2),
      nitscheStressDeriv contactMeasureFam σn vecHybridJump contactBodyJump γ₀ contactMeshSize i
        (tangentialHybridShift τ) = 0 := by
    intro τ i
    rw [nitscheStressDeriv_def, hjump_shift τ i, smul_zero, sub_zero, tangentialHybridShift_def,
      mkProductDisp_snd, Pi.zero_apply, map_zero]
  refine ⟨fun u τ ↦ ?_, fun u v τ ↦ ?_⟩
  · have ha0 : activeFormA .case1 0 aBody u (tangentialHybridShift τ) = 0 := by
      simp [tangentialHybridShift_def]
    have hb0 : formB contactMeasureFam σn vecHybridJump contactBodyJump ρ γ₀ contactMeshSize mode u
        (tangentialHybridShift τ) = 0 := by
      rw [formB_def]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [formBi_def, hderiv_shift τ i, inner_zero_right, mul_zero]
    have hc0 : formC contactMeasureFam σn γ₀ contactMeshSize u (tangentialHybridShift τ) = 0 := by
      rw [formC_def]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [formCi_def, tangentialHybridShift_def, mkProductDisp_snd, Pi.zero_apply, map_zero,
        inner_zero_right, mul_zero]
    have hl0 : formL (0 : StrongDual ℝ (Lp Euc2 2 μContact)) lBody (tangentialHybridShift τ) =
        0 := by
      simp [formL_def, tangentialHybridShift_def]
    rw [formA_def, ha0, hb0, hc0, hl0]; ring
  · have ha_eq : activeFormA .case1 0 aBody (u + tangentialHybridShift τ) v =
        activeFormA .case1 0 aBody u v := by
      simp [tangentialHybridShift_def]
    have hc_eq : formC contactMeasureFam σn γ₀ contactMeshSize (u + tangentialHybridShift τ) v =
        formC contactMeasureFam σn γ₀ contactMeshSize u v := by
      rw [formC_add_left]
      have hc0 : formC contactMeasureFam σn γ₀ contactMeshSize (tangentialHybridShift τ) v = 0 := by
        rw [formC_def]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [formCi_def, tangentialHybridShift_def, mkProductDisp_snd, Pi.zero_apply, map_zero,
          inner_zero_left, mul_zero]
      rw [hc0, add_zero]
    have hb_eq : formB contactMeasureFam σn vecHybridJump contactBodyJump ρ γ₀ contactMeshSize mode
          (u + tangentialHybridShift τ) v =
        formB contactMeasureFam σn vecHybridJump contactBodyJump ρ γ₀ contactMeshSize mode u v := by
      rw [formB_def, formB_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hstress_eq :
          nitscheStressOp contactMeasureFam σn vecHybridJump contactBodyJump ρ γ₀ contactMeshSize
              mode i (u + tangentialHybridShift τ) =
            nitscheStressOp contactMeasureFam σn vecHybridJump contactBodyJump ρ γ₀ contactMeshSize
              mode i u := by
        have hns := nitscheNormalStress_sub_eq_deriv contactMeasureFam σn vecHybridJump
          contactBodyJump ρ γ₀ contactMeshSize i (u + tangentialHybridShift τ) u
        rw [add_sub_cancel_left, hderiv_shift τ i] at hns
        rw [nitscheStressOp_def, nitscheStressOp_def, sub_eq_zero.mp hns]
      rw [formBi_def, formBi_def, hstress_eq]
    rw [formA_def, ha_eq, hb_eq, hc_eq, ← formA_def]

/-- Case 1 tangential hybrid kernel counterexample: for **every** `γ₀ > sharpInverseConst lam μ`,
arbitrary body loads `lBody`, arbitrary initial gap `ρ`, and any constraint mode `mode` with
`mode 0 = .equality`, on the full `2`-dimensional `ℝ²`-valued constant hybrid space
`constContactVecSubmodule` in `HybridCase.case1` (`a₀ = 0`, `l₀ = 0`), a discrete solution
`u_h ∈ Wh` exists, and for every `τ : ℝ` the tangential shift `u_h + tangentialHybridShift τ ∈ Wh`
is also a discrete solution (distinct from `u_h` whenever `τ ≠ 0`). -/
theorem exists_case1_tangential_hybrid_nonunique {lam μ : Fin 2 → ℝ}
    (hlam : ∀ i, 0 < lam i) (hμ : ∀ i, 0 < μ i)
    (lBody : ∀ i : Fin 2, StrongDual ℝ (ClampedBodySpace i))
    (ρ : ∀ _ : Fin 2, Lp ℝ 2 μContact)
    (mode : Fin 2 → ConstraintMode) (hmode0 : mode 0 = .equality)
    {γ₀ : ℝ} (hγ_gt : sharpInverseConst lam μ < γ₀) :
    let Vh : ∀ i : Fin 2, Submodule ℝ (ClampedBodySpace i) := fun _ ↦ ⊤
    let Wh := discreteProductSubmodule constContactVecSubmodule Vh
    let aBody := contactBodyBilin lam μ
    let σn := contactBodyNormalStress lam μ
    ∃ u_h ∈ Wh,
      (∀ v ∈ Wh,
        formA contactMeasureFam .case1 0 aBody σn vecHybridJump contactBodyJump ρ γ₀
            contactMeshSize mode u_h v =
          formL (0 : StrongDual ℝ (Lp Euc2 2 μContact)) lBody v) ∧
      (∀ τ : ℝ,
        u_h + tangentialHybridShift τ ∈ Wh ∧
          (∀ v ∈ Wh,
            formA contactMeasureFam .case1 0 aBody σn vecHybridJump contactBodyJump ρ γ₀
                contactMeshSize mode (u_h + tangentialHybridShift τ) v =
              formL (0 : StrongDual ℝ (Lp Euc2 2 μContact)) lBody v) ∧
          (τ ≠ 0 → u_h + tangentialHybridShift τ ≠ u_h)) := by
  intro Vh Wh aBody σn
  have hmod_pos : ∀ i, 0 < lam i + 2 * μ i := fun i ↦ by linarith [hlam i, hμ i]
  have hC₁_pos : 0 < sharpInverseConst lam μ := sharpInverseConst_pos (hlam 0) (hmod_pos 0)
  have hγ_pos : 0 < γ₀ := lt_trans hC₁_pos hγ_gt
  let α_coer := min (μ 0) (μ 1)
  have hα_pos : 0 < α_coer := lt_min (hμ 0) (hμ 1)
  have haBody_coer : ∀ i (w : ClampedBodySpace i), α_coer * ‖w‖ ^ 2 ≤ aBody i w w :=
    contactBodyBilin_coercive (fun i ↦ (hlam i).le) hμ
  let e_norm : Euc2 := WithLp.toLp 2 ![1, 0]
  let e_tan : Euc2 := WithLp.toLp 2 ![0, 1]
  let Vh₀_norm : Submodule ℝ (Lp Euc2 2 μContact) := ℝ ∙ constContactVecLp e_norm
  have hVh₀_le : Vh₀_norm ≤ constContactVecSubmodule := by
    rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨e_norm, rfl⟩
  have hinj_norm : ∀ v₀ ∈ Vh₀_norm, vecHybridJump 0 v₀ = 0 → v₀ = 0 := by
    intro v₀ hv₀ hj0
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv₀
    rw [map_smul, vecHybridJump_constContactVecLp, interfaceNormalToBody_apply.1] at hj0
    have hin1 : inner ℝ (WithLp.toLp 2 ![(1 : ℝ), 0]) e_norm = 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e_norm]
    rw [hin1] at hj0
    have hnorm0 := congrArg norm hj0
    rw [norm_smul, Real.norm_eq_abs, norm_constContactLp, norm_zero, abs_one, mul_one,
      abs_eq_zero] at hnorm0
    rw [hnorm0, zero_smul]
  have hinv_norm : ∀ w ∈ discreteProductSubmodule Vh₀_norm Vh,
      stressSeminormSq contactMeasureFam σn γ₀ contactMeshSize w ≤
        sharpInverseConst lam μ * γ₀⁻¹ * activeEnergyNormSq .case1 0 aBody w := fun w _ ↦
    stressSeminormSq_le_sharpInverseConst .case1 0 hγ_pos (fun i ↦ (hμ i).le) hmod_pos
      (fun hc ↦ by cases hc) w
  obtain ⟨⟨u_h, hu_h_norm⟩, hu_sol_norm, -⟩ :=
    (existsUnique_discrete_solution_case1 contactMeasureFam 0 aBody lBody Vh₀_norm Vh σn
      vecHybridJump contactBodyJump ρ hγ_pos hγ_gt hα_pos contactMeshSize_pos mode 0 hmode0
      hinj_norm haBody_coer hinv_norm).1
  have hu_h_Wh : u_h ∈ Wh := ⟨hVh₀_le hu_h_norm.1, hu_h_norm.2⟩
  obtain ⟨hformA_right_shift, hformA_left_shift⟩ :=
    tangentialHybridShift_formA_invariant lam μ lBody ρ mode γ₀
  have hu_sol_Wh : ∀ v ∈ Wh,
      formA contactMeasureFam .case1 0 aBody σn vecHybridJump contactBodyJump ρ γ₀ contactMeshSize
          mode u_h v =
        formL (0 : StrongDual ℝ (Lp Euc2 2 μContact)) lBody v := by
    intro v hv
    obtain ⟨w, hw⟩ := hv.1
    have hw_split : w = w.ofLp 0 • e_norm + w.ofLp 1 • e_tan := by
      ext c; fin_cases c <;> simp [e_norm, e_tan]
    let v_norm : ProductDisp (Lp Euc2 2 μContact) ClampedBodySpace :=
      mkProductDisp (w.ofLp 0 • constContactVecLp e_norm) v.snd
    have hv_norm_mem : v_norm ∈ discreteProductSubmodule Vh₀_norm Vh :=
      ⟨Submodule.mem_span_singleton.mpr ⟨w.ofLp 0, rfl⟩, hv.2⟩
    have hv_eq : v = v_norm + tangentialHybridShift (w.ofLp 1) := by
      refine productDisp_ext ?_ fun i ↦ ?_
      · have h1 : constContactVecLp w = v.fst := hw
        calc
          v.fst = constContactVecLp w := h1.symm
          _ = constContactVecLp (w.ofLp 0 • e_norm + w.ofLp 1 • e_tan) := by rw [← hw_split]
          _ = w.ofLp 0 • constContactVecLp e_norm + w.ofLp 1 • constContactVecLp e_tan := by
            rw [map_add, map_smul, map_smul]
      · simp [v_norm, tangentialHybridShift_def]
    rw [hv_eq, formA_add_right, formL_add,
      hu_sol_norm ⟨v_norm, hv_norm_mem⟩, hformA_right_shift u_h (w.ofLp 1)]
  refine ⟨u_h, hu_h_Wh, hu_sol_Wh, fun τ ↦
    ⟨Wh.add_mem hu_h_Wh (tangentialHybridShift_mem_discrete τ), fun v hv ↦ ?_,
      fun hτ heq ↦ tangentialHybridShift_ne_zero hτ ((add_eq_left).mp heq)⟩⟩
  rw [hformA_left_shift u_h v τ]
  exact hu_sol_Wh v hv

/-- Concrete Hertz specialization of `exists_case1_tangential_hybrid_nonunique` at
`γ₀ = 12 * sharpInverseConst hertzLambda hertzMu + 1` and `mode = ![.equality, .inequality]`. -/
theorem hertz_case1_tangential_hybrid_counterexample :
    let Vh : ∀ i : Fin 2, Submodule ℝ (ClampedBodySpace i) := fun _ ↦ ⊤
    let Wh := discreteProductSubmodule constContactVecSubmodule Vh
    let aBody := contactBodyBilin hertzLambda hertzMu
    let σn := contactBodyNormalStress hertzLambda hertzMu
    let mode : Fin 2 → ConstraintMode := ![.equality, .inequality]
    let γ₀ := 12 * sharpInverseConst hertzLambda hertzMu + 1
    ∃ u_h u_h' : ProductDisp (Lp Euc2 2 μContact) ClampedBodySpace,
      u_h ∈ Wh ∧ u_h' ∈ Wh ∧ u_h ≠ u_h' ∧
        (∀ v ∈ Wh,
          formA contactMeasureFam .case1 0 aBody σn vecHybridJump contactBodyJump 0 γ₀
              contactMeshSize mode u_h v =
            formL (0 : StrongDual ℝ (Lp Euc2 2 μContact)) 0 v) ∧
        (∀ v ∈ Wh,
          formA contactMeasureFam .case1 0 aBody σn vecHybridJump contactBodyJump 0 γ₀
              contactMeshSize mode u_h' v =
            formL (0 : StrongDual ℝ (Lp Euc2 2 μContact)) 0 v) := by
  have hmod0 : 0 < hertzLambda 0 + 2 * hertzMu 0 := by
    linarith [hertzLambda_pos 0, hertzMu_pos 0]
  have hC₁_pos : 0 < sharpInverseConst hertzLambda hertzMu :=
    sharpInverseConst_pos (hertzLambda_pos 0) hmod0
  have hγ_gt : sharpInverseConst hertzLambda hertzMu <
      12 * sharpInverseConst hertzLambda hertzMu + 1 := by linarith
  obtain ⟨u_h, hu_h, hsol, hshift⟩ := exists_case1_tangential_hybrid_nonunique hertzLambda_pos
    hertzMu_pos 0 0 ![.equality, .inequality] rfl hγ_gt
  obtain ⟨hu_h', hsol', hne⟩ := hshift 1
  exact ⟨u_h, u_h + tangentialHybridShift 1, hu_h, hu_h', (hne one_ne_zero).symm, hsol, hsol'⟩

end Papers.arxiv_2501_16882
