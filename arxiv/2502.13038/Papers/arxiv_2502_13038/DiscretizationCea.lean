module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. D. Ledger, W. R. B. Lionheart, J. Elgy,
   "How far are two symmetric matrices from commuting? With an application to object
   characterisation and identification in metal detection", arXiv:2502.13038,
   https://arxiv.org/abs/2502.13038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_13038.AposterioriIndicators

import Papers.arxiv_2502_13038.MPTWeakSolWitnesses
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Conforming hp-FEM Subspaces, Céa Quasi-Optimality, and Convergence Rates

This module formalizes the conforming $\mathbf{H}_0(\mathrm{curl}, \Omega)$ Galerkin subspaces,
discrete weak formulations, Céa quasi-optimality estimates, and algebraic/exponential
$hp$-refinement convergence rates from Sections 5.1 and 5.3 of P. D. Ledger, W. R. B. Lionheart,
and J. Elgy, *"How far are two symmetric matrices from commuting? With an application to object
characterisation and identification in metal detection"* (`arXiv:2502.13038v1`), under standard
Lean axioms on genuine three-dimensional $\mathbf{H}_0(\mathrm{curl}, \Omega)$ spaces.

## Main declarations

* `Papers.arxiv_2502_13038.IsConformingCurlSubspace`,
  `Papers.arxiv_2502_13038.exists_nontrivial_isConformingCurlSubspace`: conforming finite
  element subspaces $X^{hp} \cap X^\varepsilon \subset \mathbf{H}_0(\mathrm{curl}, \Omega)$ and
  non-vacuity on smooth compactly supported 3D vector fields.
* `Papers.arxiv_2502_13038.IsMPTHpMagnetostaticWeakSol`,
  `Papers.arxiv_2502_13038.IsMPTHpEddyWeakSol`,
  `Papers.arxiv_2502_13038.exists_nonzero_isMPTHpMagnetostatic_and_eddyWeakSol`: Galerkin
  discrete weak formulations of the $\varepsilon$-regularized magnetostatic and eddy-current
  transmission problems and unconditional non-degenerate joint existence witness.
* `Papers.arxiv_2502_13038.cea_quasi_optimality_regMagnetostatic`,
  `Papers.arxiv_2502_13038.cea_quasi_optimality_regEddy`,
  `Papers.arxiv_2502_13038.cea_quasi_optimality_of_isMPTHpMagnetostaticWeakSol`,
  `Papers.arxiv_2502_13038.cea_quasi_optimality_of_isMPTHpEddyWeakSol`: Céa quasi-optimality
  in the $\mathbf{H}(\mathrm{curl}, \Omega)$ norm from Galerkin orthogonality, coercivity, and
  continuity, and direct corollaries for discrete Galerkin weak solutions.
* `Papers.arxiv_2502_13038.algHpRate`, `Papers.arxiv_2502_13038.expHpRate`: algebraic
  $h$-refinement rate (`lines 1031–1033`) and exponential $hp$-refinement rate (`Eq. (64)`) with
  nonnegativity and antitonicity in $N_{\mathrm{dof}}$.

## Source correspondence

Corresponds to `arXiv:2502.13038v1` (`mptnumanalpaperv8.tex`):
* Section 5.1 (lines 825–839): conforming Galerkin subspaces and
  discrete magnetostatic and eddy-current weak problems.
* Section 5.3 (lines 1028–1055): Céa quasi-optimality and algebraic/exponential $hp$-refinement
  convergence rates (`lines 1031–1037`, `Eq. (64)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2502_13038

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

/-! ### Conforming `hp`-FEM Subspaces, Weak Formulations, and Céa Quasi-Optimality -/

/-- A conforming curl finite element subspace $X^{hp} \cap X^\varepsilon \subseteq
\mathbf{H}_0(\mathrm{curl}, \Omega)$, modeled as a $\mathbb{C}$-submodule of field-curl pairs
whose elements all lie in `MemH0CurlOn Ω`. -/
def IsConformingCurlSubspace (Ω : Set Euclid3)
    (Xhp : Submodule ℂ ((Euclid3 → Vec3C) × (Euclid3 → Vec3C))) : Prop :=
  ∀ p ∈ Xhp, MemH0CurlOn Ω p.1 p.2

/-- Unfolding characterization of `IsConformingCurlSubspace`. -/
@[grind =]
lemma isConformingCurlSubspace_iff {Ω : Set Euclid3}
    {Xhp : Submodule ℂ ((Euclid3 → Vec3C) × (Euclid3 → Vec3C))} :
    IsConformingCurlSubspace Ω Xhp ↔ ∀ p ∈ Xhp, MemH0CurlOn Ω p.1 p.2 := Iff.rfl

/-- Any smooth compactly supported vector field supported inside an open domain $\Omega$ spans
a nontrivial conforming subspace `Xhp` satisfying `IsConformingCurlSubspace Ω Xhp`. -/
theorem exists_nontrivial_isConformingCurlSubspace {Ω : Set Euclid3}
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ (Xhp : Submodule ℂ ((Euclid3 → Vec3C) × (Euclid3 → Vec3C)))
      (p : (Euclid3 → Vec3C) × (Euclid3 → Vec3C)),
      IsConformingCurlSubspace Ω Xhp ∧ p ∈ Xhp ∧ ¬ (p.1 =ᵐ[volume.restrict Ω] 0) ∧
        ¬ (p.2 =ᵐ[volume.restrict Ω] 0) := by
  obtain ⟨u, w, hu_ne, hw_ne, huw⟩ := exists_not_ae_zero_memH0CurlOn hΩ hne
  let p : (Euclid3 → Vec3C) × (Euclid3 → Vec3C) := (u, w)
  refine ⟨Submodule.span ℂ {p}, p, ?_, Submodule.subset_span (mem_singleton p), hu_ne, hw_ne⟩
  intro q hq
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hq
  refine ⟨huw.1.const_smul c, huw.2.1.const_smul c, fun Φ hΦ ↦ ?_⟩
  have h1 : (fun x ↦ ⟪(c • p).1 x, classicalCurlVec3C Φ x⟫_ℂ) =
      fun x ↦ starRingEnd ℂ c * ⟪p.1 x, classicalCurlVec3C Φ x⟫_ℂ :=
    funext fun x ↦ by simp [inner_smul_left]
  have h2 : (fun x ↦ ⟪(c • p).2 x, Φ x⟫_ℂ) = fun x ↦ starRingEnd ℂ c * ⟪p.2 x, Φ x⟫_ℂ :=
    funext fun x ↦ by simp [inner_smul_left]
  rw [h1, h2, integral_const_mul, integral_const_mul, huw.2.2 Φ hΦ]

/-- Discrete Galerkin $\varepsilon$-regularized magnetostatic problem on a conforming subspace
`Xhp` (`mptnumanalpaperv8.tex`, Section 5.1, lines 828–837). -/
def IsMPTHpMagnetostaticWeakSol (B Ω : Set Euclid3) (μr ε : ℝ)
    (Xhp : Submodule ℂ ((Euclid3 → Vec3C) × (Euclid3 → Vec3C)))
    (θ0Tildehp curlθ0Tildehp : Fin 3 → Euclid3 → Vec3C) : Prop :=
  (∀ i : Fin 3, (θ0Tildehp i, curlθ0Tildehp i) ∈ Xhp) ∧
  ∀ (i : Fin 3) (w curlw : Euclid3 → Vec3C), (w, curlw) ∈ Xhp →
    (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) * ⟪curlw ξ, curlθ0Tildehp i ξ⟫_ℂ) +
      (ε : ℂ) * (∫ ξ in Ω, ⟪w ξ, θ0Tildehp i ξ⟫_ℂ) =
      ∫ ξ in B, ((1 - μr⁻¹ : ℝ) : ℂ) *
        ⟪curlw ξ, (2 : ℂ) • realToVec3C (EuclideanSpace.single i 1)⟫_ℂ

/-- Unfolding characterization of `IsMPTHpMagnetostaticWeakSol`. -/
@[grind =]
lemma isMPTHpMagnetostaticWeakSol_iff {B Ω : Set Euclid3} {μr ε : ℝ}
    {Xhp : Submodule ℂ ((Euclid3 → Vec3C) × (Euclid3 → Vec3C))}
    {θ0Tildehp curlθ0Tildehp : Fin 3 → Euclid3 → Vec3C} :
    IsMPTHpMagnetostaticWeakSol B Ω μr ε Xhp θ0Tildehp curlθ0Tildehp ↔
      (∀ i : Fin 3, (θ0Tildehp i, curlθ0Tildehp i) ∈ Xhp) ∧
      ∀ (i : Fin 3) (w curlw : Euclid3 → Vec3C), (w, curlw) ∈ Xhp →
        (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) * ⟪curlw ξ, curlθ0Tildehp i ξ⟫_ℂ) +
          (ε : ℂ) * (∫ ξ in Ω, ⟪w ξ, θ0Tildehp i ξ⟫_ℂ) =
          ∫ ξ in B, ((1 - μr⁻¹ : ℝ) : ℂ) *
            ⟪curlw ξ, (2 : ℂ) • realToVec3C (EuclideanSpace.single i 1)⟫_ℂ := Iff.rfl

/-- Discrete Galerkin $\varepsilon$-regularized eddy-current problem on a conforming subspace `Xhp`
(`mptnumanalpaperv8.tex`, Section 5.1, eq. in lines 834–837). -/
def IsMPTHpEddyWeakSol (B Ω : Set Euclid3) (μr ν ε : ℝ)
    (Xhp : Submodule ℂ ((Euclid3 → Vec3C) × (Euclid3 → Vec3C)))
    (θ0Tildehp θ1hp curlθ1hp : Fin 3 → Euclid3 → Vec3C) : Prop :=
  (∀ i : Fin 3, (θ1hp i, curlθ1hp i) ∈ Xhp) ∧
  ∀ (i : Fin 3) (w curlw : Euclid3 → Vec3C), (w, curlw) ∈ Xhp →
    (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) * ⟪curlw ξ, curlθ1hp i ξ⟫_ℂ) -
      Complex.I * (ν : ℂ) * (∫ ξ in B, ⟪w ξ, θ1hp i ξ⟫_ℂ) +
      (ε : ℂ) * (∫ ξ in (Ω \ closure B), ⟪w ξ, θ1hp i ξ⟫_ℂ) =
      Complex.I * (ν : ℂ) * (∫ ξ in B, ⟪w ξ, theta0Total θ0Tildehp i ξ⟫_ℂ)

/-- Unfolding characterization of `IsMPTHpEddyWeakSol`. -/
@[grind =]
lemma isMPTHpEddyWeakSol_iff {B Ω : Set Euclid3} {μr ν ε : ℝ}
    {Xhp : Submodule ℂ ((Euclid3 → Vec3C) × (Euclid3 → Vec3C))}
    {θ0Tildehp θ1hp curlθ1hp : Fin 3 → Euclid3 → Vec3C} :
    IsMPTHpEddyWeakSol B Ω μr ν ε Xhp θ0Tildehp θ1hp curlθ1hp ↔
      (∀ i : Fin 3, (θ1hp i, curlθ1hp i) ∈ Xhp) ∧
      ∀ (i : Fin 3) (w curlw : Euclid3 → Vec3C), (w, curlw) ∈ Xhp →
        (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) * ⟪curlw ξ, curlθ1hp i ξ⟫_ℂ) -
          Complex.I * (ν : ℂ) * (∫ ξ in B, ⟪w ξ, θ1hp i ξ⟫_ℂ) +
          (ε : ℂ) * (∫ ξ in (Ω \ closure B), ⟪w ξ, θ1hp i ξ⟫_ℂ) =
          Complex.I * (ν : ℂ) * (∫ ξ in B, ⟪w ξ, theta0Total θ0Tildehp i ξ⟫_ℂ) := Iff.rfl

private lemma memH0CurlOn_smul {Ω : Set Euclid3} (c : ℂ) {u curlu : Euclid3 → Vec3C}
    (hu : MemH0CurlOn Ω u curlu) : MemH0CurlOn Ω (c • u) (c • curlu) := by
  refine ⟨hu.1.const_smul c, hu.2.1.const_smul c, fun Φ hΦ ↦ ?_⟩
  have h1 : (fun x ↦ ⟪(c • u) x, classicalCurlVec3C Φ x⟫_ℂ) =
      fun x ↦ starRingEnd ℂ c * ⟪u x, classicalCurlVec3C Φ x⟫_ℂ :=
    funext fun x ↦ by simp [inner_smul_left]
  have h2 : (fun x ↦ ⟪(c • curlu) x, Φ x⟫_ℂ) = fun x ↦ starRingEnd ℂ c * ⟪curlu x, Φ x⟫_ℂ :=
    funext fun x ↦ by simp [inner_smul_left]
  rw [h1, h2, integral_const_mul, integral_const_mul, hu.2.2 Φ hΦ]

/-- Unconditional non-degenerate joint existence witness for the discrete Galerkin
$\varepsilon$-regularized magnetostatic and eddy-current weak formulations on a conforming
subspace `Xhp` over concentric three-dimensional balls $B(0, 1) \subset B(0, 2)$ for every
$\mu_r, \nu, \varepsilon > 0$. -/
theorem exists_nonzero_isMPTHpMagnetostatic_and_eddyWeakSol {μr ν ε : ℝ}
    (hμr : 0 < μr) (hν : 0 < ν) (hε : 0 < ε) :
    let B : Set Euclid3 := ball (0 : Euclid3) 1
    let Ω : Set Euclid3 := ball (0 : Euclid3) 2
    ∃ (Xhp : Submodule ℂ ((Euclid3 → Vec3C) × (Euclid3 → Vec3C)))
      (θ0Tildehp curlθ0Tildehp θ1hp curlθ1hp : Fin 3 → Euclid3 → Vec3C),
      IsConformingCurlSubspace Ω Xhp ∧
      IsMPTHpMagnetostaticWeakSol B Ω μr ε Xhp θ0Tildehp curlθ0Tildehp ∧
      IsMPTHpEddyWeakSol B Ω μr ν ε Xhp θ0Tildehp θ1hp curlθ1hp ∧
      (μr = 1 → ∀ i : Fin 3, ¬ (θ1hp i =ᵐ[volume.restrict B] 0)) ∧
      (μr ≠ 1 → ∀ i : Fin 3, ¬ (curlθ0Tildehp i =ᵐ[volume.restrict Ω] 0)) := by
  intro B Ω
  obtain ⟨θ0Tildeε, curlθ0Tildeε, θ1ε, curlθ1ε, _, _, _, hreg0, hreg1, hne1, hne0⟩ :=
    exists_nonzero_isMPTRegMagnetostatic_and_eddyWeakSol hμr hν hε
  let Xhp : Submodule ℂ ((Euclid3 → Vec3C) × (Euclid3 → Vec3C)) :=
    Submodule.span ℂ
      ((Set.range fun i : Fin 3 ↦ (θ0Tildeε i, curlθ0Tildeε i)) ∪
        (Set.range fun i : Fin 3 ↦ (θ1ε i, curlθ1ε i)))
  have hX : IsConformingCurlSubspace Ω Xhp := by
    intro p hp
    refine Submodule.span_induction (p := fun q _ ↦ MemH0CurlOn Ω q.1 q.2)
      (fun q hq ↦ ?_) ?_ (fun x y _ _ hx hy ↦ ?_) (fun c x _ hx ↦ ?_) hp
    · rcases hq with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact (isMPTRegMagnetostaticWeakSol_iff.mp hreg0).1 i
      · exact (isMPTRegEddyWeakSol_iff.mp hreg1).1 i
    · exact ⟨MemLp.zero, MemLp.zero, fun _ _ ↦ by simp⟩
    · exact memH0CurlOn_add_of_isBounded isBounded_ball hx hy
    · exact memH0CurlOn_smul c hx
  refine ⟨Xhp, θ0Tildeε, curlθ0Tildeε, θ1ε, curlθ1ε, hX, ?_, ?_, hne1, hne0⟩
  · refine ⟨fun i ↦ Submodule.subset_span (Or.inl ⟨i, rfl⟩), fun i w curlw hw ↦ ?_⟩
    simpa only [basisVec3C_def] using
      (isMPTRegMagnetostaticWeakSol_iff.mp hreg0).2 i w curlw (hX (w, curlw) hw)
  · refine ⟨fun i ↦ Submodule.subset_span (Or.inr ⟨i, rfl⟩), fun i w curlw hw ↦ ?_⟩
    exact (isMPTRegEddyWeakSol_iff.mp hreg1).2 i w curlw (hX (w, curlw) hw)

private lemma sq_hcurlNormOn (Ω : Set Euclid3) (u curlu : Euclid3 → Vec3C) :
    hcurlNormOn Ω u curlu ^ 2 = (∫ ξ in Ω, ‖u ξ‖ ^ 2) + ∫ ξ in Ω, ‖curlu ξ‖ ^ 2 := by
  rw [hcurlNormOn_def]
  exact Real.sq_sqrt (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _))

private lemma aestronglyMeasurable_inv_permC {B Ω : Set Euclid3} (hB : MeasurableSet B) (μr : ℝ) :
    AEStronglyMeasurable (fun ξ ↦ ((piecewisePermeability B μr ξ)⁻¹ : ℂ)) (volume.restrict Ω) := by
  have hinv : AEStronglyMeasurable (fun ξ ↦ (piecewisePermeability B μr ξ)⁻¹)
      (volume.restrict Ω) :=
    ((measurable_piecewisePermeability hB μr).inv).aestronglyMeasurable
  have hc : (fun ξ ↦ ((piecewisePermeability B μr ξ)⁻¹ : ℂ)) =
      fun ξ ↦ Complex.ofRealCLM ((piecewisePermeability B μr ξ)⁻¹) := funext fun ξ ↦ by
    simp [Complex.ofReal_inv]
  rw [hc]
  exact Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hinv

private lemma integrable_inv_perm_inner {B Ω : Set Euclid3} (hB : MeasurableSet B) {μr : ℝ}
    (hμr : 0 < μr) {u v : Euclid3 → Vec3C} (hu : MemLp u 2 (volume.restrict Ω))
    (hv : MemLp v 2 (volume.restrict Ω)) :
    Integrable (fun ξ ↦ ((piecewisePermeability B μr ξ)⁻¹ : ℂ) * ⟪u ξ, v ξ⟫_ℂ)
      (volume.restrict Ω) := by
  refine (hu.integrable_inner hv).bdd_mul (c := max 1 μr⁻¹)
    (aestronglyMeasurable_inv_permC hB μr) (.of_forall fun ξ ↦ ?_)
  rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_piecewisePermeability_pos B hμr ξ)]
  exact inv_piecewisePermeability_le_max B μr ξ

private lemma integrable_inv_perm_norm_sq {B Ω : Set Euclid3} (hB : MeasurableSet B) {μr : ℝ}
    (hμr : 0 < μr) {u : Euclid3 → Vec3C} (hu : MemLp u 2 (volume.restrict Ω)) :
    Integrable (fun ξ ↦ (piecewisePermeability B μr ξ)⁻¹ * ‖u ξ‖ ^ 2) (volume.restrict Ω) := by
  have hm : AEStronglyMeasurable (fun ξ ↦ (piecewisePermeability B μr ξ)⁻¹) (volume.restrict Ω) :=
    ((measurable_piecewisePermeability hB μr).inv).aestronglyMeasurable
  refine (hu.integrable_norm_pow two_ne_zero).bdd_mul (c := max 1 μr⁻¹) hm (.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (inv_piecewisePermeability_pos B hμr ξ)]
  exact inv_piecewisePermeability_le_max B μr ξ

private lemma norm_setIntegral_weighted_inner_le {S : Set Euclid3} {w : Euclid3 → ℝ}
    (hw_meas : AEStronglyMeasurable (fun ξ ↦ (w ξ : ℂ)) (volume.restrict S))
    {M : ℝ} (hM : 0 ≤ M) (hw_bdd : ∀ ξ, |w ξ| ≤ M)
    {u v : Euclid3 → Vec3C} (hu : MemLp u 2 (volume.restrict S))
    (hv : MemLp v 2 (volume.restrict S)) :
    ‖∫ ξ in S, (w ξ : ℂ) * ⟪u ξ, v ξ⟫_ℂ‖ ≤ M * l2NormOn S u * l2NormOn S v := by
  let _ := hw_meas
  let u1 : Euclid3 → Vec3C := fun ξ ↦ (‖u ξ‖ : ℂ) • EuclideanSpace.single (0 : Fin 3) (1 : ℂ)
  let v1 : Euclid3 → Vec3C := fun ξ ↦ (‖v ξ‖ : ℂ) • EuclideanSpace.single (0 : Fin 3) (1 : ℂ)
  have hu1_meas : AEStronglyMeasurable u1 (volume.restrict S) :=
    ((Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable.norm).smul
      aestronglyMeasurable_const)
  have hv1_meas : AEStronglyMeasurable v1 (volume.restrict S) :=
    ((Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable.norm).smul
      aestronglyMeasurable_const)
  have he1 : ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℂ) : Vec3C)‖ = 1 := by
    rw [PiLp.norm_single, norm_one]
  have hu1_lp : MemLp u1 2 (volume.restrict S) :=
    hu.norm.of_le_mul hu1_meas (c := 1) (.of_forall fun ξ ↦ by
      simp only [u1, norm_smul, Complex.norm_real, norm_norm, he1, mul_one, one_mul, le_rfl])
  have hv1_lp : MemLp v1 2 (volume.restrict S) :=
    hv.norm.of_le_mul hv1_meas (c := 1) (.of_forall fun ξ ↦ by
      simp only [v1, norm_smul, Complex.norm_real, norm_norm, he1, mul_one, one_mul, le_rfl])
  have hcs1 := norm_setIntegral_inner_le_l2NormOn hu1_lp hv1_lp
  have hnu : l2NormOn S u1 = l2NormOn S u := by
    simp only [l2NormOn_def, u1, norm_smul, Complex.norm_real, norm_norm, he1, mul_one]
  have hnv : l2NormOn S v1 = l2NormOn S v := by
    simp only [l2NormOn_def, v1, norm_smul, Complex.norm_real, norm_norm, he1, mul_one]
  have hinner1 (ξ : Euclid3) : ⟪u1 ξ, v1 ξ⟫_ℂ = ((‖u ξ‖ * ‖v ξ‖ : ℝ) : ℂ) := by
    simp only [u1, v1, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    have hself : ⟪(EuclideanSpace.single (0 : Fin 3) (1 : ℂ) : Vec3C),
        (EuclideanSpace.single (0 : Fin 3) (1 : ℂ) : Vec3C)⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, he1]; simp
    rw [hself]; push_cast; ring
  have hcs_real : (∫ ξ in S, ‖u ξ‖ * ‖v ξ‖) ≤ l2NormOn S u * l2NormOn S v := by
    have heq_int : (∫ ξ in S, ⟪u1 ξ, v1 ξ⟫_ℂ) = ((∫ ξ in S, ‖u ξ‖ * ‖v ξ‖ : ℝ) : ℂ) := by
      simp_rw [hinner1]; exact integral_ofReal
    rw [heq_int, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      hnu, hnv] at hcs1
    exact hcs1
  have hnorm_uv : Integrable (fun ξ ↦ ‖u ξ‖ * ‖v ξ‖) (volume.restrict S) := by
    refine Integrable.mono'
      (((hu.integrable_norm_pow two_ne_zero).add (hv.integrable_norm_pow two_ne_zero)).div_const 2)
      (hu.aestronglyMeasurable.norm.mul hv.aestronglyMeasurable.norm) (.of_forall fun ξ ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    nlinarith [sq_nonneg (‖u ξ‖ - ‖v ξ‖)]
  calc ‖∫ ξ in S, (w ξ : ℂ) * ⟪u ξ, v ξ⟫_ℂ‖
      ≤ ∫ ξ in S, ‖(w ξ : ℂ) * ⟪u ξ, v ξ⟫_ℂ‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ ξ in S, M * (‖u ξ‖ * ‖v ξ‖) := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          (hnorm_uv.const_mul M) (.of_forall fun ξ ↦ ?_)
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hw_bdd ξ) (norm_inner_le_norm _ _) (norm_nonneg _) hM
    _ = M * ∫ ξ in S, ‖u ξ‖ * ‖v ξ‖ := integral_const_mul M _
    _ ≤ M * (l2NormOn S u * l2NormOn S v) := mul_le_mul_of_nonneg_left hcs_real hM
    _ = M * l2NormOn S u * l2NormOn S v := (mul_assoc _ _ _).symm

private lemma cea_from_coercivity_continuity {α_c M : ℝ} (hα_c : 0 < α_c) (hM : 0 ≤ M)
    {e_norm d_norm : ℝ} (he_nn : 0 ≤ e_norm) (hd_nn : 0 ≤ d_norm)
    (hce : α_c * e_norm ^ 2 ≤ M * e_norm * d_norm) :
    e_norm ≤ (M / α_c) * d_norm := by
  by_cases he0 : e_norm = 0
  · rw [he0]; exact mul_nonneg (div_nonneg hM hα_c.le) hd_nn
  · have he_pos : 0 < e_norm := lt_of_le_of_ne he_nn (Ne.symm he0)
    rw [div_mul_eq_mul_div, le_div_iff₀ hα_c]
    nlinarith

private lemma cauchy_schwarz_pair_prod (a₁ b₁ a₂ b₂ : ℝ) :
    a₁ * b₁ + a₂ * b₂ ≤ Real.sqrt (a₁ ^ 2 + a₂ ^ 2) * Real.sqrt (b₁ ^ 2 + b₂ ^ 2) := by
  have h1 : 0 ≤ Real.sqrt (a₁ ^ 2 + a₂ ^ 2) * Real.sqrt (b₁ ^ 2 + b₂ ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq : (a₁ * b₁ + a₂ * b₂) ^ 2 ≤
      (Real.sqrt (a₁ ^ 2 + a₂ ^ 2) * Real.sqrt (b₁ ^ 2 + b₂ ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)]
  exact (le_abs_self _).trans (abs_le.mpr (abs_le_of_sq_le_sq' hsq h1))

/-- **Céa's lemma for the $\varepsilon$-regularized magnetostatic problem**: if
`uε` satisfies the Galerkin orthogonality identity against a conforming subspace `Xhp` and
`uhp ∈ Xhp`, then
$\|\mathbf{u}^\varepsilon - \mathbf{u}^{hp}\|_{\mathbf{H}(\mathrm{curl}, \Omega)} \le
\frac{\max(\max(1, \mu_r^{-1}), \varepsilon)}{\min(\min(1, \mu_r^{-1}), \varepsilon)}
\|\mathbf{u}^\varepsilon - \mathbf{v}\|_{\mathbf{H}(\mathrm{curl}, \Omega)}$
for every $\mathbf{v} \in X^{hp}$. -/
theorem cea_quasi_optimality_regMagnetostatic {B Ω : Set Euclid3} (hB : MeasurableSet B)
    {μr ε : ℝ} (hμr : 0 < μr) (hε : 0 < ε)
    {Xhp : Submodule ℂ ((Euclid3 → Vec3C) × (Euclid3 → Vec3C))}
    (hX : IsConformingCurlSubspace Ω Xhp)
    {uε curluε uhp curluhp : Euclid3 → Vec3C}
    (huε : MemH0CurlOn Ω uε curluε) (huhp : (uhp, curluhp) ∈ Xhp)
    (horth : ∀ (w curlw : Euclid3 → Vec3C), (w, curlw) ∈ Xhp →
      (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
          ⟪curlw ξ, curluε ξ - curluhp ξ⟫_ℂ) +
        (ε : ℂ) * (∫ ξ in Ω, ⟪w ξ, uε ξ - uhp ξ⟫_ℂ) = 0)
    {v curlv : Euclid3 → Vec3C} (hv : (v, curlv) ∈ Xhp) :
    hcurlNormOn Ω (uε - uhp) (curluε - curluhp) ≤
      (max (max 1 μr⁻¹) ε / min (min 1 μr⁻¹) ε) *
        hcurlNormOn Ω (uε - v) (curluε - curlv) := by
  have huhp_h0 := hX (uhp, curluhp) huhp
  have hv_h0 := hX (v, curlv) hv
  have he_u : MemLp (uε - uhp) 2 (volume.restrict Ω) := huε.1.sub huhp_h0.1
  have he_c : MemLp (curluε - curluhp) 2 (volume.restrict Ω) := huε.2.1.sub huhp_h0.2.1
  have hd_u : MemLp (uε - v) 2 (volume.restrict Ω) := huε.1.sub hv_h0.1
  have hd_c : MemLp (curluε - curlv) 2 (volume.restrict Ω) := huε.2.1.sub hv_h0.2.1
  have hwhp : (v - uhp, curlv - curluhp) ∈ Xhp := by
    have hs := Xhp.sub_mem hv huhp
    simpa [Prod.fst_sub, Prod.snd_sub] using hs
  have ha_eq : (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
        ⟪(curluε - curluhp) ξ, (curluε - curluhp) ξ⟫_ℂ) +
      (ε : ℂ) * (∫ ξ in Ω, ⟪(uε - uhp) ξ, (uε - uhp) ξ⟫_ℂ) =
      (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
        ⟪(curluε - curlv) ξ, (curluε - curluhp) ξ⟫_ℂ) +
      (ε : ℂ) * (∫ ξ in Ω, ⟪(uε - v) ξ, (uε - uhp) ξ⟫_ℂ) := by
    have hw0 := horth (v - uhp) (curlv - curluhp) hwhp
    have hc_split : (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
          ⟪(curluε - curluhp) ξ, (curluε - curluhp) ξ⟫_ℂ) -
        (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
          ⟪(curluε - curlv) ξ, (curluε - curluhp) ξ⟫_ℂ) =
        ∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
          ⟪(curlv - curluhp) ξ, curluε ξ - curluhp ξ⟫_ℂ := by
      rw [← integral_sub (integrable_inv_perm_inner hB hμr he_c he_c)
        (integrable_inv_perm_inner hB hμr hd_c he_c)]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      simp only [Pi.sub_apply]
      rw [← mul_sub, ← inner_sub_left]
      congr 2; ext k; simp only [PiLp.sub_apply]; ring
    have hu_split : (∫ ξ in Ω, ⟪(uε - uhp) ξ, (uε - uhp) ξ⟫_ℂ) -
        (∫ ξ in Ω, ⟪(uε - v) ξ, (uε - uhp) ξ⟫_ℂ) =
        ∫ ξ in Ω, ⟪(v - uhp) ξ, uε ξ - uhp ξ⟫_ℂ := by
      rw [← integral_sub (he_u.integrable_inner he_u) (hd_u.integrable_inner he_u)]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      simp only [Pi.sub_apply, ← inner_sub_left]
      congr 1; ext k; simp only [PiLp.sub_apply]; ring
    linear_combination hw0 + hc_split + (ε : ℂ) * hu_split
  let α_c : ℝ := min (min 1 μr⁻¹) ε
  let M : ℝ := max (max 1 μr⁻¹) ε
  have hα_pos : 0 < α_c := lt_min (lt_min zero_lt_one (inv_pos.mpr hμr)) hε
  have hM_nn : 0 ≤ M := le_trans zero_le_one (le_trans (le_max_left 1 μr⁻¹) (le_max_left _ _))
  have hm_min : ∀ ξ, α_c ≤ (piecewisePermeability B μr ξ)⁻¹ := fun ξ ↦
    le_trans (min_le_left _ _) (min_le_inv_piecewisePermeability B μr ξ)
  have hm_max : ∀ ξ, |(piecewisePermeability B μr ξ)⁻¹| ≤ M := fun ξ ↦ by
    rw [abs_of_pos (inv_piecewisePermeability_pos B hμr ξ)]
    exact le_trans (inv_piecewisePermeability_le_max B μr ξ) (le_max_left _ _)
  have hcoerc_c : (∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ * ‖(curluε - curluhp) ξ‖ ^ 2) ≥
      α_c * ∫ ξ in Ω, ‖(curluε - curluhp) ξ‖ ^ 2 := by
    rw [← integral_const_mul]
    exact integral_mono ((he_c.integrable_norm_pow two_ne_zero).const_mul α_c)
      (integrable_inv_perm_norm_sq hB hμr he_c)
      fun ξ ↦ mul_le_mul_of_nonneg_right (hm_min ξ) (sq_nonneg _)
  have hcoerc_u : (∫ ξ in Ω, ‖(uε - uhp) ξ‖ ^ 2) * ε ≥ α_c * ∫ ξ in Ω, ‖(uε - uhp) ξ‖ ^ 2 := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hlhs_norm : α_c * hcurlNormOn Ω (uε - uhp) (curluε - curluhp) ^ 2 ≤
      ‖(∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
          ⟪(curluε - curluhp) ξ, (curluε - curluhp) ξ⟫_ℂ) +
        (ε : ℂ) * (∫ ξ in Ω, ⟪(uε - uhp) ξ, (uε - uhp) ξ⟫_ℂ)‖ := by
    have hc_ofReal : (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
          ⟪(curluε - curluhp) ξ, (curluε - curluhp) ξ⟫_ℂ) =
        ((∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ * ‖(curluε - curluhp) ξ‖ ^ 2 : ℝ) : ℂ) := by
      have hpt (ξ : Euclid3) : ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
          ⟪(curluε - curluhp) ξ, (curluε - curluhp) ξ⟫_ℂ =
          (((piecewisePermeability B μr ξ)⁻¹ * ‖(curluε - curluhp) ξ‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      simp_rw [hpt]; exact integral_ofReal
    have hu_ofReal : (∫ ξ in Ω, ⟪(uε - uhp) ξ, (uε - uhp) ξ⟫_ℂ) =
        ((∫ ξ in Ω, ‖(uε - uhp) ξ‖ ^ 2 : ℝ) : ℂ) := by
      have hpt (ξ : Euclid3) : ⟪(uε - uhp) ξ, (uε - uhp) ξ⟫_ℂ =
          ((‖(uε - uhp) ξ‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      simp_rw [hpt]; exact integral_ofReal
    rw [hc_ofReal, hu_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (add_nonneg
        (integral_nonneg fun ξ ↦
          mul_nonneg (inv_piecewisePermeability_pos B hμr ξ).le (sq_nonneg _))
        (mul_nonneg hε.le (integral_nonneg fun _ ↦ sq_nonneg _))), sq_hcurlNormOn]
    linarith
  have hc_le : ‖∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
      ⟪(curluε - curlv) ξ, (curluε - curluhp) ξ⟫_ℂ‖ ≤
      M * l2NormOn Ω (curluε - curlv) * l2NormOn Ω (curluε - curluhp) := by
    have hpt : (fun ξ ↦ ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
          ⟪(curluε - curlv) ξ, (curluε - curluhp) ξ⟫_ℂ) =
        fun ξ ↦ (((piecewisePermeability B μr ξ)⁻¹ : ℝ) : ℂ) *
          ⟪(curluε - curlv) ξ, (curluε - curluhp) ξ⟫_ℂ := by
      ext ξ; simp [Complex.ofReal_inv]
    rw [hpt]
    exact norm_setIntegral_weighted_inner_le
      (by simpa [Complex.ofReal_inv] using aestronglyMeasurable_inv_permC hB μr)
      hM_nn hm_max hd_c he_c
  have hu_le : ‖(ε : ℂ) * (∫ ξ in Ω, ⟪(uε - v) ξ, (uε - uhp) ξ⟫_ℂ)‖ ≤
      M * (l2NormOn Ω (uε - v) * l2NormOn Ω (uε - uhp)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
    exact mul_le_mul (le_max_right _ _) (norm_setIntegral_inner_le_l2NormOn hd_u he_u)
      (norm_nonneg _) hM_nn
  have hcs_pair : l2NormOn Ω (curluε - curlv) * l2NormOn Ω (curluε - curluhp) +
      l2NormOn Ω (uε - v) * l2NormOn Ω (uε - uhp) ≤
      hcurlNormOn Ω (uε - uhp) (curluε - curluhp) * hcurlNormOn Ω (uε - v) (curluε - curlv) := by
    have hp := cauchy_schwarz_pair_prod (l2NormOn Ω (uε - uhp)) (l2NormOn Ω (uε - v))
      (l2NormOn Ω (curluε - curluhp)) (l2NormOn Ω (curluε - curlv))
    simp only [sq_l2NormOn] at hp
    rw [← hcurlNormOn_def, ← hcurlNormOn_def] at hp
    linarith
  have hrhs_bound : ‖(∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
          ⟪(curluε - curlv) ξ, (curluε - curluhp) ξ⟫_ℂ) +
        (ε : ℂ) * (∫ ξ in Ω, ⟪(uε - v) ξ, (uε - uhp) ξ⟫_ℂ)‖ ≤
      M * hcurlNormOn Ω (uε - uhp) (curluε - curluhp) *
        hcurlNormOn Ω (uε - v) (curluε - curlv) := by
    calc ‖_ + _‖ ≤ _ + _ := norm_add_le _ _
      _ ≤ M * (l2NormOn Ω (curluε - curlv) * l2NormOn Ω (curluε - curluhp)) +
            M * (l2NormOn Ω (uε - v) * l2NormOn Ω (uε - uhp)) :=
          add_le_add (hc_le.trans_eq (mul_assoc _ _ _)) hu_le
      _ = M * (l2NormOn Ω (curluε - curlv) * l2NormOn Ω (curluε - curluhp) +
            l2NormOn Ω (uε - v) * l2NormOn Ω (uε - uhp)) := by ring
      _ ≤ M * (hcurlNormOn Ω (uε - uhp) (curluε - curluhp) *
            hcurlNormOn Ω (uε - v) (curluε - curlv)) :=
          mul_le_mul_of_nonneg_left hcs_pair hM_nn
      _ = M * hcurlNormOn Ω (uε - uhp) (curluε - curluhp) *
            hcurlNormOn Ω (uε - v) (curluε - curlv) := by ring
  rw [ha_eq] at hlhs_norm
  exact cea_from_coercivity_continuity hα_pos hM_nn (hcurlNormOn_nonneg _ _ _)
    (hcurlNormOn_nonneg _ _ _) (hlhs_norm.trans hrhs_bound)

private lemma complex_norm_ge_re_sub_im_div_sqrt_two (z : ℂ) :
    (z.re - z.im) / Real.sqrt 2 ≤ ‖z‖ := by
  have h1 : |z.re - z.im| ≤ Real.sqrt 2 * ‖z‖ := by
    have hsq : (z.re - z.im) ^ 2 ≤ (Real.sqrt 2 * ‖z‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Complex.sq_norm, Complex.normSq_apply]
      nlinarith [sq_nonneg (z.re + z.im)]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
  linarith [le_abs_self (z.re - z.im)]

private lemma setIntegral_partition_add_of_ae {B Ω : Set Euclid3} (hB : MeasurableSet B)
    (hsub : B ⊆ Ω) (hfr : volume (frontier B) = 0) {f : Euclid3 → ℝ}
    (hf : Integrable f (volume.restrict Ω)) :
    (∫ ξ in Ω, f ξ) = (∫ ξ in B, f ξ) + (∫ ξ in (Ω \ closure B), f ξ) := by
  have hdiff_ae : (Ω \ closure B : Set Euclid3) =ᵐ[volume] (Ω \ B) := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun x hx ↦ ?_) (by simp : volume (∅ : Set Euclid3) = 0),
      measure_mono_null (fun x hx ↦ ?_) hfr⟩
    · exact absurd (subset_closure (by_contra fun hB' ↦ hx.2 ⟨hx.1.1, hB'⟩)) hx.1.2
    · exact ⟨by_contra fun hcl ↦ hx.2 ⟨hx.1.1, hcl⟩, fun hi ↦ hx.1.2 (interior_subset hi)⟩
  have hset_diff : (∫ ξ in (Ω \ closure B), f ξ) = ∫ ξ in (Ω \ B), f ξ :=
    setIntegral_congr_set hdiff_ae
  have hsplit := integral_add_measure
    (hf.mono_measure
      (Measure.restrict_le_self : (volume.restrict Ω).restrict B ≤ volume.restrict Ω))
    (hf.mono_measure
      (Measure.restrict_le_self : (volume.restrict Ω).restrict Bᶜ ≤ volume.restrict Ω))
  rw [Measure.restrict_add_restrict_compl hB] at hsplit
  rw [hset_diff, hsplit, Measure.restrict_restrict hB, Measure.restrict_restrict hB.compl,
    inter_comm B Ω, inter_eq_self_of_subset_right hsub, inter_comm Bᶜ Ω, ← Set.sdiff_eq]

/-- **Céa's lemma for the $\varepsilon$-regularized eddy-current problem**: when
$B \subseteq \Omega$ is measurable with $\mathrm{vol}(\partial B) = 0$, $0 < \mu_r$, $0 < \nu$,
and $0 < \varepsilon$, the eddy-current sesquilinear form is coercive on
$\mathbf{H}_0(\mathrm{curl}, \Omega)$ with constant
$\min(\min(1, \mu_r^{-1}), \min(\nu, \varepsilon)) / \sqrt{2}$ and continuous with constant
$\max(\max(1, \mu_r^{-1}), \nu + \varepsilon)$, yielding Céa quasi-optimality on any conforming
subspace `Xhp`. -/
theorem cea_quasi_optimality_regEddy {B Ω : Set Euclid3} (hB : MeasurableSet B)
    (hsub : B ⊆ Ω) (hfr : volume (frontier B) = 0)
    {μr ν ε : ℝ} (hμr : 0 < μr) (hν : 0 < ν) (hε : 0 < ε)
    {Xhp : Submodule ℂ ((Euclid3 → Vec3C) × (Euclid3 → Vec3C))}
    (hX : IsConformingCurlSubspace Ω Xhp)
    {uε curluε uhp curluhp : Euclid3 → Vec3C}
    (huε : MemH0CurlOn Ω uε curluε) (huhp : (uhp, curluhp) ∈ Xhp)
    (horth : ∀ (w curlw : Euclid3 → Vec3C), (w, curlw) ∈ Xhp →
      (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
          ⟪curlw ξ, curluε ξ - curluhp ξ⟫_ℂ) -
        Complex.I * (ν : ℂ) * (∫ ξ in B, ⟪w ξ, uε ξ - uhp ξ⟫_ℂ) +
        (ε : ℂ) * (∫ ξ in (Ω \ closure B), ⟪w ξ, uε ξ - uhp ξ⟫_ℂ) = 0)
    {v curlv : Euclid3 → Vec3C} (hv : (v, curlv) ∈ Xhp) :
    hcurlNormOn Ω (uε - uhp) (curluε - curluhp) ≤
      (Real.sqrt 2 * max (max 1 μr⁻¹) (ν + ε) / min (min 1 μr⁻¹) (min ν ε)) *
        hcurlNormOn Ω (uε - v) (curluε - curlv) := by
  have huhp_h0 := hX (uhp, curluhp) huhp
  have hv_h0 := hX (v, curlv) hv
  have he_u : MemLp (uε - uhp) 2 (volume.restrict Ω) := huε.1.sub huhp_h0.1
  have he_c : MemLp (curluε - curluhp) 2 (volume.restrict Ω) := huε.2.1.sub huhp_h0.2.1
  have hd_u : MemLp (uε - v) 2 (volume.restrict Ω) := huε.1.sub hv_h0.1
  have hd_c : MemLp (curluε - curlv) 2 (volume.restrict Ω) := huε.2.1.sub hv_h0.2.1
  have he_uB : MemLp (uε - uhp) 2 (volume.restrict B) :=
    he_u.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hd_uB : MemLp (uε - v) 2 (volume.restrict B) :=
    hd_u.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hOc_sub : Ω \ closure B ⊆ Ω := sdiff_subset
  have he_uOc : MemLp (uε - uhp) 2 (volume.restrict (Ω \ closure B)) :=
    he_u.mono_measure (Measure.restrict_mono hOc_sub le_rfl)
  have hd_uOc : MemLp (uε - v) 2 (volume.restrict (Ω \ closure B)) :=
    hd_u.mono_measure (Measure.restrict_mono hOc_sub le_rfl)
  have hwhp : (v - uhp, curlv - curluhp) ∈ Xhp := by
    have hs := Xhp.sub_mem hv huhp
    simpa [Prod.fst_sub, Prod.snd_sub] using hs
  have ha_eq : (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
        ⟪(curluε - curluhp) ξ, (curluε - curluhp) ξ⟫_ℂ) -
      Complex.I * (ν : ℂ) * (∫ ξ in B, ⟪(uε - uhp) ξ, (uε - uhp) ξ⟫_ℂ) +
      (ε : ℂ) * (∫ ξ in (Ω \ closure B), ⟪(uε - uhp) ξ, (uε - uhp) ξ⟫_ℂ) =
      (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
        ⟪(curluε - curlv) ξ, (curluε - curluhp) ξ⟫_ℂ) -
      Complex.I * (ν : ℂ) * (∫ ξ in B, ⟪(uε - v) ξ, (uε - uhp) ξ⟫_ℂ) +
      (ε : ℂ) * (∫ ξ in (Ω \ closure B), ⟪(uε - v) ξ, (uε - uhp) ξ⟫_ℂ) := by
    have hw0 := horth (v - uhp) (curlv - curluhp) hwhp
    have hc_split : (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
          ⟪(curluε - curluhp) ξ, (curluε - curluhp) ξ⟫_ℂ) -
        (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
          ⟪(curluε - curlv) ξ, (curluε - curluhp) ξ⟫_ℂ) =
        ∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
          ⟪(curlv - curluhp) ξ, curluε ξ - curluhp ξ⟫_ℂ := by
      rw [← integral_sub (integrable_inv_perm_inner hB hμr he_c he_c)
        (integrable_inv_perm_inner hB hμr hd_c he_c)]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      simp only [Pi.sub_apply]
      rw [← mul_sub, ← inner_sub_left]
      congr 2; ext k; simp only [PiLp.sub_apply]; ring
    have huB_split : (∫ ξ in B, ⟪(uε - uhp) ξ, (uε - uhp) ξ⟫_ℂ) -
        (∫ ξ in B, ⟪(uε - v) ξ, (uε - uhp) ξ⟫_ℂ) =
        ∫ ξ in B, ⟪(v - uhp) ξ, uε ξ - uhp ξ⟫_ℂ := by
      rw [← integral_sub (he_uB.integrable_inner he_uB) (hd_uB.integrable_inner he_uB)]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      simp only [Pi.sub_apply, ← inner_sub_left]
      congr 1; ext k; simp only [PiLp.sub_apply]; ring
    have huOc_split : (∫ ξ in (Ω \ closure B), ⟪(uε - uhp) ξ, (uε - uhp) ξ⟫_ℂ) -
        (∫ ξ in (Ω \ closure B), ⟪(uε - v) ξ, (uε - uhp) ξ⟫_ℂ) =
        ∫ ξ in (Ω \ closure B), ⟪(v - uhp) ξ, uε ξ - uhp ξ⟫_ℂ := by
      rw [← integral_sub (he_uOc.integrable_inner he_uOc) (hd_uOc.integrable_inner he_uOc)]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      simp only [Pi.sub_apply, ← inner_sub_left]
      congr 1; ext k; simp only [PiLp.sub_apply]; ring
    linear_combination hw0 + hc_split - Complex.I * (ν : ℂ) * huB_split + (ε : ℂ) * huOc_split
  let α_c : ℝ := min (min 1 μr⁻¹) (min ν ε)
  let M : ℝ := max (max 1 μr⁻¹) (ν + ε)
  have hα_pos : 0 < α_c := lt_min (lt_min zero_lt_one (inv_pos.mpr hμr)) (lt_min hν hε)
  have hM_nn : 0 ≤ M := le_trans zero_le_one (le_trans (le_max_left 1 μr⁻¹) (le_max_left _ _))
  let z_lhs : ℂ :=
    (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
      ⟪(curluε - curluhp) ξ, (curluε - curluhp) ξ⟫_ℂ) -
    Complex.I * (ν : ℂ) * (∫ ξ in B, ⟪(uε - uhp) ξ, (uε - uhp) ξ⟫_ℂ) +
    (ε : ℂ) * (∫ ξ in (Ω \ closure B), ⟪(uε - uhp) ξ, (uε - uhp) ξ⟫_ℂ)
  have hre_im : z_lhs.re - z_lhs.im =
      (∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ * ‖(curluε - curluhp) ξ‖ ^ 2) +
      ε * (∫ ξ in (Ω \ closure B), ‖(uε - uhp) ξ‖ ^ 2) +
      ν * (∫ ξ in B, ‖(uε - uhp) ξ‖ ^ 2) := by
    have hc_ofReal : (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
          ⟪(curluε - curluhp) ξ, (curluε - curluhp) ξ⟫_ℂ) =
        ((∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ * ‖(curluε - curluhp) ξ‖ ^ 2 : ℝ) : ℂ) := by
      have hpt (ξ : Euclid3) : ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
          ⟪(curluε - curluhp) ξ, (curluε - curluhp) ξ⟫_ℂ =
          (((piecewisePermeability B μr ξ)⁻¹ * ‖(curluε - curluhp) ξ‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      simp_rw [hpt]; exact integral_ofReal
    have huB_ofReal : (∫ ξ in B, ⟪(uε - uhp) ξ, (uε - uhp) ξ⟫_ℂ) =
        ((∫ ξ in B, ‖(uε - uhp) ξ‖ ^ 2 : ℝ) : ℂ) := by
      have hpt (ξ : Euclid3) : ⟪(uε - uhp) ξ, (uε - uhp) ξ⟫_ℂ =
          ((‖(uε - uhp) ξ‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      simp_rw [hpt]; exact integral_ofReal
    have huOc_ofReal : (∫ ξ in (Ω \ closure B), ⟪(uε - uhp) ξ, (uε - uhp) ξ⟫_ℂ) =
        ((∫ ξ in (Ω \ closure B), ‖(uε - uhp) ξ‖ ^ 2 : ℝ) : ℂ) := by
      have hpt (ξ : Euclid3) : ⟪(uε - uhp) ξ, (uε - uhp) ξ⟫_ℂ =
          ((‖(uε - uhp) ξ‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      simp_rw [hpt]; exact integral_ofReal
    simp only [z_lhs, hc_ofReal, huB_ofReal, huOc_ofReal, Complex.add_re, Complex.sub_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.sub_im, Complex.mul_im]
    ring
  have hpart := setIntegral_partition_add_of_ae hB hsub hfr (he_u.integrable_norm_pow two_ne_zero)
  have hcoerc_c : α_c * ∫ ξ in Ω, ‖(curluε - curluhp) ξ‖ ^ 2 ≤
      ∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ * ‖(curluε - curluhp) ξ‖ ^ 2 := by
    rw [← integral_const_mul]
    exact integral_mono ((he_c.integrable_norm_pow two_ne_zero).const_mul α_c)
      (integrable_inv_perm_norm_sq hB hμr he_c)
      fun ξ ↦ mul_le_mul_of_nonneg_right
        (le_trans (min_le_left _ _) (min_le_inv_piecewisePermeability B μr ξ)) (sq_nonneg _)
  have hcoerc_u : α_c * ∫ ξ in Ω, ‖(uε - uhp) ξ‖ ^ 2 ≤
      ε * (∫ ξ in (Ω \ closure B), ‖(uε - uhp) ξ‖ ^ 2) +
        ν * (∫ ξ in B, ‖(uε - uhp) ξ‖ ^ 2) := by
    have hα_ν : α_c ≤ ν := le_trans (min_le_right _ _) (min_le_left _ _)
    have hα_ε : α_c ≤ ε := le_trans (min_le_right _ _) (min_le_right _ _)
    have hiB : 0 ≤ ∫ ξ in B, ‖(uε - uhp) ξ‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hiOc : 0 ≤ ∫ ξ in (Ω \ closure B), ‖(uε - uhp) ξ‖ ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [hpart, mul_add]
    nlinarith
  have hlhs_norm : (α_c / Real.sqrt 2) * hcurlNormOn Ω (uε - uhp) (curluε - curluhp) ^ 2 ≤
      ‖z_lhs‖ := by
    refine le_trans ?_ (complex_norm_ge_re_sub_im_div_sqrt_two z_lhs)
    rw [hre_im, sq_hcurlNormOn, div_mul_eq_mul_div,
      div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr (by norm_num))]
    linarith
  have hc_le : ‖∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
      ⟪(curluε - curlv) ξ, (curluε - curluhp) ξ⟫_ℂ‖ ≤
      M * l2NormOn Ω (curluε - curlv) * l2NormOn Ω (curluε - curluhp) := by
    have hpt : (fun ξ ↦ ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
          ⟪(curluε - curlv) ξ, (curluε - curluhp) ξ⟫_ℂ) =
        fun ξ ↦ (((piecewisePermeability B μr ξ)⁻¹ : ℝ) : ℂ) *
          ⟪(curluε - curlv) ξ, (curluε - curluhp) ξ⟫_ℂ := by
      ext ξ; simp [Complex.ofReal_inv]
    rw [hpt]
    have hm_max : ∀ ξ, |(piecewisePermeability B μr ξ)⁻¹| ≤ M := fun ξ ↦ by
      rw [abs_of_pos (inv_piecewisePermeability_pos B hμr ξ)]
      exact le_trans (inv_piecewisePermeability_le_max B μr ξ) (le_max_left _ _)
    exact norm_setIntegral_weighted_inner_le
      (by simpa [Complex.ofReal_inv] using aestronglyMeasurable_inv_permC hB μr)
      hM_nn hm_max hd_c he_c
  have huB_le : ‖Complex.I * (ν : ℂ) * (∫ ξ in B, ⟪(uε - v) ξ, (uε - uhp) ξ⟫_ℂ)‖ ≤
      ν * (l2NormOn Ω (uε - v) * l2NormOn Ω (uε - uhp)) := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hν]
    have h1 := norm_setIntegral_inner_le_l2NormOn hd_uB he_uB
    have h2 := l2NormOn_mono hsub hd_u
    have h3 := l2NormOn_mono hsub he_u
    exact mul_le_mul_of_nonneg_left
      (h1.trans (mul_le_mul h2 h3 (l2NormOn_nonneg _ _) (l2NormOn_nonneg _ _))) hν.le
  have huOc_le : ‖(ε : ℂ) * (∫ ξ in (Ω \ closure B), ⟪(uε - v) ξ, (uε - uhp) ξ⟫_ℂ)‖ ≤
      ε * (l2NormOn Ω (uε - v) * l2NormOn Ω (uε - uhp)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
    have h1 := norm_setIntegral_inner_le_l2NormOn hd_uOc he_uOc
    have h2 := l2NormOn_mono hOc_sub hd_u
    have h3 := l2NormOn_mono hOc_sub he_u
    exact mul_le_mul_of_nonneg_left
      (h1.trans (mul_le_mul h2 h3 (l2NormOn_nonneg _ _) (l2NormOn_nonneg _ _))) hε.le
  have hu_tot : ‖Complex.I * (ν : ℂ) * (∫ ξ in B, ⟪(uε - v) ξ, (uε - uhp) ξ⟫_ℂ)‖ +
      ‖(ε : ℂ) * (∫ ξ in (Ω \ closure B), ⟪(uε - v) ξ, (uε - uhp) ξ⟫_ℂ)‖ ≤
      M * (l2NormOn Ω (uε - v) * l2NormOn Ω (uε - uhp)) := by
    have hM_νε : ν + ε ≤ M := le_max_right _ _
    have hprod_nn : 0 ≤ l2NormOn Ω (uε - v) * l2NormOn Ω (uε - uhp) :=
      mul_nonneg (l2NormOn_nonneg _ _) (l2NormOn_nonneg _ _)
    linarith [mul_le_mul_of_nonneg_right hM_νε hprod_nn]
  have hcs_pair : l2NormOn Ω (curluε - curlv) * l2NormOn Ω (curluε - curluhp) +
      l2NormOn Ω (uε - v) * l2NormOn Ω (uε - uhp) ≤
      hcurlNormOn Ω (uε - uhp) (curluε - curluhp) * hcurlNormOn Ω (uε - v) (curluε - curlv) := by
    have hp := cauchy_schwarz_pair_prod (l2NormOn Ω (uε - uhp)) (l2NormOn Ω (uε - v))
      (l2NormOn Ω (curluε - curluhp)) (l2NormOn Ω (curluε - curlv))
    simp only [sq_l2NormOn] at hp
    rw [← hcurlNormOn_def, ← hcurlNormOn_def] at hp
    linarith
  have hrhs_bound : ‖(∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
          ⟪(curluε - curlv) ξ, (curluε - curluhp) ξ⟫_ℂ) -
        Complex.I * (ν : ℂ) * (∫ ξ in B, ⟪(uε - v) ξ, (uε - uhp) ξ⟫_ℂ) +
        (ε : ℂ) * (∫ ξ in (Ω \ closure B), ⟪(uε - v) ξ, (uε - uhp) ξ⟫_ℂ)‖ ≤
      M * hcurlNormOn Ω (uε - uhp) (curluε - curluhp) *
        hcurlNormOn Ω (uε - v) (curluε - curlv) := by
    have htri : ‖(∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
            ⟪(curluε - curlv) ξ, (curluε - curluhp) ξ⟫_ℂ) -
          Complex.I * (ν : ℂ) * (∫ ξ in B, ⟪(uε - v) ξ, (uε - uhp) ξ⟫_ℂ) +
          (ε : ℂ) * (∫ ξ in (Ω \ closure B), ⟪(uε - v) ξ, (uε - uhp) ξ⟫_ℂ)‖ ≤
        ‖∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
            ⟪(curluε - curlv) ξ, (curluε - curluhp) ξ⟫_ℂ‖ +
          ‖Complex.I * (ν : ℂ) * (∫ ξ in B, ⟪(uε - v) ξ, (uε - uhp) ξ⟫_ℂ)‖ +
          ‖(ε : ℂ) * (∫ ξ in (Ω \ closure B), ⟪(uε - v) ξ, (uε - uhp) ξ⟫_ℂ)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    refine htri.trans ?_
    calc _ ≤ M * (l2NormOn Ω (curluε - curlv) * l2NormOn Ω (curluε - curluhp)) +
            M * (l2NormOn Ω (uε - v) * l2NormOn Ω (uε - uhp)) :=
          by linarith [hc_le, hu_tot]
      _ = M * (l2NormOn Ω (curluε - curlv) * l2NormOn Ω (curluε - curluhp) +
            l2NormOn Ω (uε - v) * l2NormOn Ω (uε - uhp)) := by ring
      _ ≤ M * (hcurlNormOn Ω (uε - uhp) (curluε - curluhp) *
            hcurlNormOn Ω (uε - v) (curluε - curlv)) :=
          mul_le_mul_of_nonneg_left hcs_pair hM_nn
      _ = M * hcurlNormOn Ω (uε - uhp) (curluε - curluhp) *
            hcurlNormOn Ω (uε - v) (curluε - curlv) := by ring
  have hcomb : (α_c / Real.sqrt 2) * hcurlNormOn Ω (uε - uhp) (curluε - curluhp) ^ 2 ≤
      M * hcurlNormOn Ω (uε - uhp) (curluε - curluhp) *
        hcurlNormOn Ω (uε - v) (curluε - curlv) := by
    calc (α_c / Real.sqrt 2) * hcurlNormOn Ω (uε - uhp) (curluε - curluhp) ^ 2
        ≤ ‖z_lhs‖ := hlhs_norm
      _ = _ := congrArg norm ha_eq
      _ ≤ _ := hrhs_bound
  have hcea := cea_from_coercivity_continuity (div_pos hα_pos (Real.sqrt_pos.mpr (by norm_num)))
    hM_nn (hcurlNormOn_nonneg _ _ _) (hcurlNormOn_nonneg _ _ _) hcomb
  exact hcea.trans_eq (by
    dsimp [M, α_c]
    rw [div_div_eq_mul_div, mul_comm (max (max 1 μr⁻¹) (ν + ε)) (Real.sqrt 2)])

/-- **Céa's lemma for discrete Galerkin magnetostatic weak solutions**: if
$(\tilde{\boldsymbol{\theta}}^{(0),\varepsilon}, \nabla \times
\tilde{\boldsymbol{\theta}}^{(0),\varepsilon})$
solves the continuous $\varepsilon$-regularized magnetostatic weak formulation and
$(\tilde{\boldsymbol{\theta}}^{(0),hp}, \nabla \times \tilde{\boldsymbol{\theta}}^{(0),hp})$
solves the Galerkin discrete weak formulation on a conforming subspace `Xhp`, then
$\tilde{\boldsymbol{\theta}}_i^{(0),hp}$ satisfies Céa quasi-optimality in
$\mathbf{H}(\mathrm{curl}, \Omega)$. -/
theorem cea_quasi_optimality_of_isMPTHpMagnetostaticWeakSol {B Ω : Set Euclid3}
    (hB : MeasurableSet B) {μr ε : ℝ} (hμr : 0 < μr) (hε : 0 < ε)
    {Xhp : Submodule ℂ ((Euclid3 → Vec3C) × (Euclid3 → Vec3C))}
    (hX : IsConformingCurlSubspace Ω Xhp)
    {θ0Tildeε curlθ0Tildeε θ0Tildehp curlθ0Tildehp : Fin 3 → Euclid3 → Vec3C}
    (hreg0 : IsMPTRegMagnetostaticWeakSol B Ω μr ε θ0Tildeε curlθ0Tildeε)
    (hhp0 : IsMPTHpMagnetostaticWeakSol B Ω μr ε Xhp θ0Tildehp curlθ0Tildehp)
    (i : Fin 3) {v curlv : Euclid3 → Vec3C} (hv : (v, curlv) ∈ Xhp) :
    hcurlNormOn Ω (θ0Tildeε i - θ0Tildehp i) (curlθ0Tildeε i - curlθ0Tildehp i) ≤
      (max (max 1 μr⁻¹) ε / min (min 1 μr⁻¹) ε) *
        hcurlNormOn Ω (θ0Tildeε i - v) (curlθ0Tildeε i - curlv) := by
  have hreg0' := isMPTRegMagnetostaticWeakSol_iff.mp hreg0
  have huε_h0 := hreg0'.1 i
  have huhp_h0 := hX _ (hhp0.1 i)
  refine cea_quasi_optimality_regMagnetostatic hB hμr hε hX huε_h0 (hhp0.1 i)
    (fun w curlw hw ↦ ?_) hv
  have hw_h0 := hX (w, curlw) hw
  have hreg_eq := hreg0'.2 i w curlw hw_h0
  rw [basisVec3C_def] at hreg_eq
  have hhp_eq := hhp0.2 i w curlw hw
  have hc_sub : (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
        ⟪curlw ξ, curlθ0Tildeε i ξ - curlθ0Tildehp i ξ⟫_ℂ) =
      (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) * ⟪curlw ξ, curlθ0Tildeε i ξ⟫_ℂ) -
      (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) * ⟪curlw ξ, curlθ0Tildehp i ξ⟫_ℂ) := by
    rw [← integral_sub (integrable_inv_perm_inner hB hμr hw_h0.2.1 huε_h0.2.1)
      (integrable_inv_perm_inner hB hμr hw_h0.2.1 huhp_h0.2.1)]
    exact integral_congr_ae (.of_forall fun ξ ↦ by dsimp only; rw [inner_sub_right, mul_sub])
  have hu_sub : (∫ ξ in Ω, ⟪w ξ, θ0Tildeε i ξ - θ0Tildehp i ξ⟫_ℂ) =
      (∫ ξ in Ω, ⟪w ξ, θ0Tildeε i ξ⟫_ℂ) - (∫ ξ in Ω, ⟪w ξ, θ0Tildehp i ξ⟫_ℂ) := by
    rw [← integral_sub (hw_h0.1.integrable_inner huε_h0.1) (hw_h0.1.integrable_inner huhp_h0.1)]
    exact integral_congr_ae (.of_forall fun ξ ↦ by dsimp only; rw [inner_sub_right])
  rw [hc_sub, hu_sub]
  linear_combination hreg_eq - hhp_eq

/-- **Céa's lemma for discrete Galerkin eddy-current weak solutions**: if
$(\boldsymbol{\theta}^{(1),\varepsilon}, \nabla \times \boldsymbol{\theta}^{(1),\varepsilon})$
solves the continuous $\varepsilon$-regularized eddy-current weak formulation and
$(\boldsymbol{\theta}^{(1),hp}, \nabla \times \boldsymbol{\theta}^{(1),hp})$ solves the
Galerkin discrete weak formulation on a conforming subspace `Xhp` with the same background
field $\tilde{\boldsymbol{\theta}}^{(0)}$, then $\boldsymbol{\theta}_i^{(1),hp}$ satisfies
Céa quasi-optimality in $\mathbf{H}(\mathrm{curl}, \Omega)$. -/
theorem cea_quasi_optimality_of_isMPTHpEddyWeakSol {B Ω : Set Euclid3}
    (hB : MeasurableSet B) (hsub : B ⊆ Ω) (hfr : volume (frontier B) = 0)
    {μr ν ε : ℝ} (hμr : 0 < μr) (hν : 0 < ν) (hε : 0 < ε)
    {Xhp : Submodule ℂ ((Euclid3 → Vec3C) × (Euclid3 → Vec3C))}
    (hX : IsConformingCurlSubspace Ω Xhp)
    {θ0Tilde θ1ε curlθ1ε θ1hp curlθ1hp : Fin 3 → Euclid3 → Vec3C}
    (hreg1 : IsMPTRegEddyWeakSol B Ω μr ν ε θ0Tilde θ1ε curlθ1ε)
    (hhp1 : IsMPTHpEddyWeakSol B Ω μr ν ε Xhp θ0Tilde θ1hp curlθ1hp)
    (i : Fin 3) {v curlv : Euclid3 → Vec3C} (hv : (v, curlv) ∈ Xhp) :
    hcurlNormOn Ω (θ1ε i - θ1hp i) (curlθ1ε i - curlθ1hp i) ≤
      (Real.sqrt 2 * max (max 1 μr⁻¹) (ν + ε) / min (min 1 μr⁻¹) (min ν ε)) *
        hcurlNormOn Ω (θ1ε i - v) (curlθ1ε i - curlv) := by
  have hreg1' := isMPTRegEddyWeakSol_iff.mp hreg1
  have huε_h0 := hreg1'.1 i
  have huhp_h0 := hX _ (hhp1.1 i)
  refine cea_quasi_optimality_regEddy hB hsub hfr hμr hν hε hX huε_h0 (hhp1.1 i)
    (fun w curlw hw ↦ ?_) hv
  have hw_h0 := hX (w, curlw) hw
  have hreg_eq := hreg1'.2 i w curlw hw_h0
  have hhp_eq := hhp1.2 i w curlw hw
  have hOc_sub : Ω \ closure B ⊆ Ω := sdiff_subset
  have hc_sub : (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
        ⟪curlw ξ, curlθ1ε i ξ - curlθ1hp i ξ⟫_ℂ) =
      (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) * ⟪curlw ξ, curlθ1ε i ξ⟫_ℂ) -
      (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) * ⟪curlw ξ, curlθ1hp i ξ⟫_ℂ) := by
    rw [← integral_sub (integrable_inv_perm_inner hB hμr hw_h0.2.1 huε_h0.2.1)
      (integrable_inv_perm_inner hB hμr hw_h0.2.1 huhp_h0.2.1)]
    exact integral_congr_ae (.of_forall fun ξ ↦ by dsimp only; rw [inner_sub_right, mul_sub])
  have huB_sub : (∫ ξ in B, ⟪w ξ, θ1ε i ξ - θ1hp i ξ⟫_ℂ) =
      (∫ ξ in B, ⟪w ξ, θ1ε i ξ⟫_ℂ) - (∫ ξ in B, ⟪w ξ, θ1hp i ξ⟫_ℂ) := by
    rw [← integral_sub
      ((hw_h0.1.mono_measure (Measure.restrict_mono hsub le_rfl)).integrable_inner
        (huε_h0.1.mono_measure (Measure.restrict_mono hsub le_rfl)))
      ((hw_h0.1.mono_measure (Measure.restrict_mono hsub le_rfl)).integrable_inner
        (huhp_h0.1.mono_measure (Measure.restrict_mono hsub le_rfl)))]
    exact integral_congr_ae (.of_forall fun ξ ↦ by dsimp only; rw [inner_sub_right])
  have huOc_sub : (∫ ξ in (Ω \ closure B), ⟪w ξ, θ1ε i ξ - θ1hp i ξ⟫_ℂ) =
      (∫ ξ in (Ω \ closure B), ⟪w ξ, θ1ε i ξ⟫_ℂ) -
      (∫ ξ in (Ω \ closure B), ⟪w ξ, θ1hp i ξ⟫_ℂ) := by
    rw [← integral_sub
      ((hw_h0.1.mono_measure (Measure.restrict_mono hOc_sub le_rfl)).integrable_inner
        (huε_h0.1.mono_measure (Measure.restrict_mono hOc_sub le_rfl)))
      ((hw_h0.1.mono_measure (Measure.restrict_mono hOc_sub le_rfl)).integrable_inner
        (huhp_h0.1.mono_measure (Measure.restrict_mono hOc_sub le_rfl)))]
    exact integral_congr_ae (.of_forall fun ξ ↦ by dsimp only; rw [inner_sub_right])
  rw [hc_sub, huB_sub, huOc_sub]
  linear_combination hreg_eq - hhp_eq

/-! ### Algebraic $h$-Refinement and Exponential $hp$-Refinement Rates (Eqs. (63)–(64)) -/

/-- Algebraic $h$-refinement convergence rate $k N_{\mathrm{dof}}^{-p/3}$
(`mptnumanalpaperv8.tex`, Section 5.3, lines 1031–1033). -/
def algHpRate (k : ℝ) (p Ndof : ℕ) : ℝ := k * (Ndof : ℝ) ^ (-(p : ℝ) / 3)

/-- Definitional unfolding of `algHpRate`. -/
@[grind =]
lemma algHpRate_def (k : ℝ) (p Ndof : ℕ) :
    algHpRate k p Ndof = k * (Ndof : ℝ) ^ (-(p : ℝ) / 3) := by
  rw [algHpRate]

/-- Nonnegativity of `algHpRate` for $0 \le k$. -/
lemma algHpRate_nonneg {k : ℝ} (hk : 0 ≤ k) (p Ndof : ℕ) : 0 ≤ algHpRate k p Ndof := by
  rw [algHpRate_def]
  exact mul_nonneg hk (Real.rpow_nonneg (Nat.cast_nonneg Ndof) _)

/-- Monotonicity of `algHpRate` in the degree-of-freedom count $1 \le N_1 \le N_2$. -/
lemma algHpRate_antitone {k : ℝ} (hk : 0 ≤ k) (p : ℕ) {N₁ N₂ : ℕ}
    (hN₁ : 1 ≤ N₁) (hN : N₁ ≤ N₂) :
    algHpRate k p N₂ ≤ algHpRate k p N₁ := by
  rw [algHpRate_def, algHpRate_def]
  refine mul_le_mul_of_nonneg_left ?_ hk
  have h1 : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr hN₁
  have h2 : (N₁ : ℝ) ≤ (N₂ : ℝ) := Nat.cast_le.mpr hN
  rw [show (-(p : ℝ) / 3) = -((p : ℝ) / 3) by ring,
    Real.rpow_neg (Nat.cast_nonneg N₂), Real.rpow_neg (Nat.cast_nonneg N₁)]
  refine inv_anti₀ (Real.rpow_pos_of_pos h1 _) ?_
  have hp : (0 : ℝ) ≤ (p : ℝ) / 3 := by positivity
  exact Real.rpow_le_rpow (Nat.cast_nonneg N₁) h2 hp

/-- Exponential $hp$-refinement convergence rate $k \exp(-a N_{\mathrm{dof}}^{\vartheta})$
(`mptnumanalpaperv8.tex`, Section 5.3, Eq. (64)). -/
def expHpRate (k a ϑ : ℝ) (Ndof : ℕ) : ℝ := k * Real.exp (-a * (Ndof : ℝ) ^ ϑ)

/-- Definitional unfolding of `expHpRate`. -/
@[grind =]
lemma expHpRate_def (k a ϑ : ℝ) (Ndof : ℕ) :
    expHpRate k a ϑ Ndof = k * Real.exp (-a * (Ndof : ℝ) ^ ϑ) := by
  rw [expHpRate]

/-- Nonnegativity of `expHpRate` for $0 \le k$. -/
lemma expHpRate_nonneg {k : ℝ} (hk : 0 ≤ k) (a ϑ : ℝ) (Ndof : ℕ) :
    0 ≤ expHpRate k a ϑ Ndof := by
  rw [expHpRate_def]
  exact mul_nonneg hk (Real.exp_pos _).le

/-- Monotonicity of `expHpRate` in the degree-of-freedom count $N_1 \le N_2$ for
$0 \le k, a, \vartheta$. -/
lemma expHpRate_antitone {k a ϑ : ℝ} (hk : 0 ≤ k) (ha : 0 ≤ a) (hϑ : 0 ≤ ϑ)
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    expHpRate k a ϑ N₂ ≤ expHpRate k a ϑ N₁ := by
  rw [expHpRate_def, expHpRate_def]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hk
  have hp := Real.rpow_le_rpow (Nat.cast_nonneg N₁) (Nat.cast_le.mpr hN) hϑ
  nlinarith

end Papers.arxiv_2502_13038
