module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damola Ajeyemi, Saber Jafarpour, Emiliano
   Dall'Anese, "Neural Network-assisted Interval Reachability for Systems with Control Barrier
   Function-Based Safe Controllers", arXiv:2504.08249 (v1), https://arxiv.org/abs/2504.08249.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_08249.FilterRegularity
public import Papers.arxiv_2504_08249.NeuralNetworkInclusion
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Trajectory Closeness Bounds for Filtered and FNN-Controlled Systems

Formalization in Lean under standard Lean axioms of the neural-network uniform approximation
assumption (Assumption 3), normed one-sided Lipschitz constants, supremum induced input-matrix
norms, exponential closeness gain factors, and repaired trajectory closeness bounds from Section 3.2
of Ajeyemi, Jafarpour, and Dall'Anese, *Neural Network-assisted Interval Reachability for Systems
with Control Barrier Function-Based Safe Controllers* (`arXiv:2504.08249v1`).

## Main declarations

- **FNN approximation error, normed one-sided Lipschitz constant, and input-matrix norm supremum**:
  `SatisfiesAssumption3`, `satisfiesAssumption3_def`, `satisfiesAssumption3_iff`,
  `SatisfiesAssumption3.exists_bound`, `satisfiesAssumption3_of_continuous`, `normedOsLipOn`,
  `normedOsLipOn_def`, `normedOsLipOn_le_coe_iff`, `normedOsLipOn_refl`, `normedOsLipOn_mono_set`,
  `exists_inducedMatrixNorm_bound_of_isCompact`, `inputMatrixNormSup`, `inputMatrixNormSup_def`,
  `inducedMatrixNorm_le_inputMatrixNormSup`, `inputMatrixNormSup_nonneg`.
- **Closeness gain factor and repaired trajectory closeness bounds**: `closenessGain`,
  `closenessGain_def`, `closenessGain_zero`, `closenessGain_nonneg`, `closenessGain_const_zero`,
  `closenessGain_const_of_ne_zero`, `closenessGain_const`, `closeness_of_solutions_osLip`,
  `closeness_of_solutions_osLip_of_assumption3`, `closeness_of_solutions_nonneg`,
  `closeness_of_solutions_nonneg_of_assumption3`, `closeness_of_solutions_crown`,
  `closeness_of_solutions_crown_zero_residual`.

## Source correspondence

- `main.tex` (`arXiv:2504.08249v1`), Section 3.2
  (Assumption 3, lines 264–265, and Theorem 1, Eqs. (9)–(10), lines 269–302):
  - Assumption 3 (lines 264–265): `SatisfiesAssumption3`,
    `SatisfiesAssumption3.exists_bound`, `satisfiesAssumption3_of_continuous`.
  - Induced input-matrix norm supremum $\ell = \sup_{x \in \mathcal{C}} \|g(x)\|_i$:
    `inputMatrixNormSup`, `inducedMatrixNorm_le_inputMatrixNormSup`, `inputMatrixNormSup_nonneg`.
  - Repaired Theorem 1 (Eqs. (9)–(10)): `closenessGain`,
    `closeness_of_solutions_osLip`, `closeness_of_solutions_osLip_of_assumption3`,
    `closeness_of_solutions_nonneg`, `closeness_of_solutions_nonneg_of_assumption3`,
    `closeness_of_solutions_crown`, and `closeness_of_solutions_crown_zero_residual`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Matrix Matrix.Norms.Elementwise NNReal Pointwise

namespace Papers.arxiv_2504_08249

/-! ### 1. Assumption 3, Normed One-Sided Lipschitz Constants, and Input-Matrix Norm Supremum -/

section Assumption3AndOsLip

/-- FNN approximation error bound on compact sets in every norm on $\mathbb{R}^m$: for any normed
space `U` equipped with a coordinate linear equivalence `eU : (Fin m → ℝ) ≃ₗ[ℝ] U` and any compact
set `C : Set (Fin n → ℝ)`, there exists `M_C ≥ 0` bounding `‖eU (N_nn x - v(x))‖` on `C`. -/
def SatisfiesAssumption3 {n m N L : ℕ} (sys : ControlAffineSystem n m)
    (κ : (Fin n → ℝ) → (Fin m → ℝ)) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (N_nn : (Fin n → ℝ) → (Fin m → ℝ)) : Prop :=
  ∀ (U : Type) [NormedAddCommGroup U] [NormedSpace ℝ U]
    (eU : (Fin m → ℝ) ≃ₗ[ℝ] U) (C : Set (Fin n → ℝ)),
    IsCompact C →
    ∃ M_C : ℝ, 0 ≤ M_C ∧ ∀ x ∈ C, ‖eU (N_nn x - cbfFilter sys κ h α ℓ x)‖ ≤ M_C

/-- Definitional unfolding of `SatisfiesAssumption3`. -/
theorem satisfiesAssumption3_def {n m N L : ℕ} (sys : ControlAffineSystem n m)
    (κ : (Fin n → ℝ) → (Fin m → ℝ)) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (N_nn : (Fin n → ℝ) → (Fin m → ℝ)) :
    SatisfiesAssumption3 sys κ h α ℓ N_nn =
      (∀ (U : Type) [NormedAddCommGroup U] [NormedSpace ℝ U]
        (eU : (Fin m → ℝ) ≃ₗ[ℝ] U) (C : Set (Fin n → ℝ)),
        IsCompact C →
        ∃ M_C : ℝ, 0 ≤ M_C ∧ ∀ x ∈ C, ‖eU (N_nn x - cbfFilter sys κ h α ℓ x)‖ ≤ M_C) := by rfl

@[grind =]
theorem satisfiesAssumption3_iff {n m N L : ℕ} {sys : ControlAffineSystem n m}
    {κ : (Fin n → ℝ) → (Fin m → ℝ)} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {N_nn : (Fin n → ℝ) → (Fin m → ℝ)} :
    SatisfiesAssumption3 sys κ h α ℓ N_nn ↔
      ∀ (U : Type) [NormedAddCommGroup U] [NormedSpace ℝ U]
        (eU : (Fin m → ℝ) ≃ₗ[ℝ] U) (C : Set (Fin n → ℝ)),
        IsCompact C →
        ∃ M_C : ℝ, 0 ≤ M_C ∧ ∀ x ∈ C, ‖eU (N_nn x - cbfFilter sys κ h α ℓ x)‖ ≤ M_C :=
  Iff.rfl

/-- Extracting the uniform approximation bound from `SatisfiesAssumption3` for a normed space `U`
in an arbitrary universe. -/
theorem SatisfiesAssumption3.exists_bound {n m N L : ℕ} {sys : ControlAffineSystem n m}
    {κ : (Fin n → ℝ) → (Fin m → ℝ)} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {N_nn : (Fin n → ℝ) → (Fin m → ℝ)}
    (hA3 : SatisfiesAssumption3 sys κ h α ℓ N_nn)
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (eU : (Fin m → ℝ) ≃ₗ[ℝ] U) {C : Set (Fin n → ℝ)} (hC : IsCompact C) :
    ∃ M_C : ℝ, 0 ≤ M_C ∧ ∀ x ∈ C, ‖eU (N_nn x - cbfFilter sys κ h α ℓ x)‖ ≤ M_C := by
  let instNorm : NormedAddCommGroup (Fin m → ℝ) :=
    NormedAddCommGroup.induced (Fin m → ℝ) U eU.toLinearMap.toAddMonoidHom eU.injective
  let instSpace : @NormedSpace ℝ (Fin m → ℝ) _ instNorm.toSeminormedAddCommGroup :=
    NormedSpace.induced ℝ (Fin m → ℝ) U eU.toLinearMap
  exact @hA3 (Fin m → ℝ) instNorm instSpace (LinearEquiv.refl ℝ (Fin m → ℝ)) C hC

/-- Continuity of both `N_nn` and `cbfFilter` implies `SatisfiesAssumption3`. -/
theorem satisfiesAssumption3_of_continuous {n m N L : ℕ} {sys : ControlAffineSystem n m}
    {κ : (Fin n → ℝ) → (Fin m → ℝ)} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {N_nn : (Fin n → ℝ) → (Fin m → ℝ)}
    (hN : Continuous N_nn) (hv : Continuous (cbfFilter sys κ h α ℓ)) :
    SatisfiesAssumption3 sys κ h α ℓ N_nn := by
  intro U _ _ eU C hC
  let g : (Fin n → ℝ) → U := fun x ↦ linearEquivCLM eU (N_nn x - cbfFilter sys κ h α ℓ x)
  have hg : Continuous g := (linearEquivCLM eU).continuous.comp (hN.sub hv)
  obtain ⟨M_C, hM⟩ := hC.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max M_C 0, le_max_right M_C 0, fun x hx ↦ ?_⟩
  have hx_bound : ‖eU (N_nn x - cbfFilter sys κ h α ℓ x)‖ ≤ M_C := by
    simpa only [g, linearEquivCLM_apply] using hM x hx
  exact hx_bound.trans (le_max_left M_C 0)

/-- One-sided Lipschitz constant of `F : (Fin n → ℝ) → (Fin n → ℝ)` on `C` with respect to the
norm transported from `X` via `eX : (Fin n → ℝ) ≃ₗ[ℝ] X`. -/
noncomputable def normedOsLipOn {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (F : (Fin n → ℝ) → (Fin n → ℝ)) (C : Set (Fin n → ℝ)) : EReal :=
  osLipOn (fun z ↦ linearEquivCLM eX (F ((linearEquivCLM eX).symm z))) (linearEquivCLM eX '' C)

/-- Definitional unfolding of `normedOsLipOn`. -/
theorem normedOsLipOn_def {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (F : (Fin n → ℝ) → (Fin n → ℝ)) (C : Set (Fin n → ℝ)) :
    normedOsLipOn eX F C =
      osLipOn (fun z ↦ linearEquivCLM eX (F ((linearEquivCLM eX).symm z)))
        (linearEquivCLM eX '' C) := by rfl

/-- Characterization of `normedOsLipOn eX F C ≤ (c : EReal)` via `NormedSpace.normTangentPos`. -/
theorem normedOsLipOn_le_coe_iff {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {eX : (Fin n → ℝ) ≃ₗ[ℝ] X} {F : (Fin n → ℝ) → (Fin n → ℝ)} {C : Set (Fin n → ℝ)} {c : ℝ} :
    normedOsLipOn eX F C ≤ (c : EReal) ↔
      ∀ x ∈ C, ∀ y ∈ C,
        NormedSpace.normTangentPos (linearEquivCLM eX (x - y))
          (linearEquivCLM eX (F x - F y)) ≤ c * ‖linearEquivCLM eX (x - y)‖ := by
  rw [normedOsLipOn_def, osLipOn_le_coe_iff]
  constructor
  · intro h x hx y hy
    have hxy := h (linearEquivCLM eX x) (Set.mem_image_of_mem _ hx)
      (linearEquivCLM eX y) (Set.mem_image_of_mem _ hy)
    simpa only [(linearEquivCLM eX).symm_apply_apply, ← map_sub] using hxy
  · intro h
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simpa only [(linearEquivCLM eX).symm_apply_apply, ← map_sub] using h x hx y hy

/-- Under `LinearEquiv.refl ℝ (Fin n → ℝ)`, `normedOsLipOn` reduces to `osLipOn`. -/
theorem normedOsLipOn_refl {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (C : Set (Fin n → ℝ)) :
    normedOsLipOn (LinearEquiv.refl ℝ (Fin n → ℝ)) F C = osLipOn F C := by
  rw [normedOsLipOn_def]
  have hid :
      (linearEquivCLM (LinearEquiv.refl ℝ (Fin n → ℝ)) : (Fin n → ℝ) → (Fin n → ℝ)) = id := by
    ext v; simp
  have hsymm :
      ((linearEquivCLM (LinearEquiv.refl ℝ (Fin n → ℝ))).symm :
        (Fin n → ℝ) → (Fin n → ℝ)) = id := by
    ext v; simp
  rw [hid, hsymm, Set.image_id]
  rfl

/-- Subset monotonicity of `normedOsLipOn`. -/
theorem normedOsLipOn_mono_set {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (F : (Fin n → ℝ) → (Fin n → ℝ)) {C₁ C₂ : Set (Fin n → ℝ)}
    (hC : C₁ ⊆ C₂) :
    normedOsLipOn eX F C₁ ≤ normedOsLipOn eX F C₂ :=
  osLipOn_mono_set _ (Set.image_mono hC)

private lemma continuousOn_inducedMatrixNorm {n m : ℕ} {X U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eU : (Fin m → ℝ) ≃ₗ[ℝ] U)
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {C : Set (Fin n → ℝ)}
    (hg : ContinuousOn g C) :
    ContinuousOn (fun z ↦ inducedMatrixNorm eX eU (g z)) C := by
  let T : Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] (U →L[ℝ] X) :=
    { toFun := matrixCLM eX eU
      map_add' := matrixCLM_add eX eU
      map_smul' := matrixCLM_smul eX eU }
  have hT_cont : Continuous T := T.continuous_of_finiteDimensional
  have heq : (fun z ↦ inducedMatrixNorm eX eU (g z)) = fun z ↦ ‖T (g z)‖ := by
    ext z; rw [inducedMatrixNorm_def]; rfl
  rw [heq]
  exact continuous_norm.comp_continuousOn (hT_cont.comp_continuousOn hg)

/-- Existence of a uniform induced-norm upper bound for a continuous matrix-valued map on a
compact set `C`. -/
theorem exists_inducedMatrixNorm_bound_of_isCompact {n m : ℕ} {X U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eU : (Fin m → ℝ) ≃ₗ[ℝ] U)
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {C : Set (Fin n → ℝ)}
    (hC : IsCompact C) (hg : ContinuousOn g C) :
    ∃ L_g : ℝ, 0 ≤ L_g ∧ ∀ z ∈ C, inducedMatrixNorm eX eU (g z) ≤ L_g := by
  obtain ⟨L_g, hLg⟩ := hC.exists_bound_of_continuousOn (continuousOn_inducedMatrixNorm eX eU hg)
  refine ⟨max L_g 0, le_max_right L_g 0, fun z hz ↦ ?_⟩
  have hle : ‖inducedMatrixNorm eX eU (g z)‖ ≤ L_g := hLg z hz
  rw [Real.norm_of_nonneg (inducedMatrixNorm_nonneg eX eU (g z))] at hle
  exact hle.trans (le_max_left L_g 0)

/-- Supremum $\ell = \sup_{z \in \mathcal{C}} \|g(z)\|_i$ of the induced input-matrix norm of
`sys.inputMatrix` over `C` with respect to `eX` and `eU`. -/
noncomputable def inputMatrixNormSup {n m : ℕ} {X U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eU : (Fin m → ℝ) ≃ₗ[ℝ] U)
    (sys : ControlAffineSystem n m) (C : Set (Fin n → ℝ)) : ℝ :=
  sSup ((fun z ↦ inducedMatrixNorm eX eU (sys.inputMatrix z)) '' C)

/-- Definitional unfolding of `inputMatrixNormSup`. -/
theorem inputMatrixNormSup_def {n m : ℕ} {X U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eU : (Fin m → ℝ) ≃ₗ[ℝ] U)
    (sys : ControlAffineSystem n m) (C : Set (Fin n → ℝ)) :
    inputMatrixNormSup eX eU sys C =
      sSup ((fun z ↦ inducedMatrixNorm eX eU (sys.inputMatrix z)) '' C) := by rfl

/-- Pointwise bound `inducedMatrixNorm eX eU (sys.inputMatrix z) ≤ inputMatrixNormSup eX eU sys C`
for `z ∈ C` when `C` is compact and `sys.inputMatrix` is continuous on `C`. -/
theorem inducedMatrixNorm_le_inputMatrixNormSup {n m : ℕ} {X U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eU : (Fin m → ℝ) ≃ₗ[ℝ] U)
    (sys : ControlAffineSystem n m) {C : Set (Fin n → ℝ)}
    (hC_compact : IsCompact C) (hg_cont : ContinuousOn sys.inputMatrix C)
    {z : Fin n → ℝ} (hz : z ∈ C) :
    inducedMatrixNorm eX eU (sys.inputMatrix z) ≤ inputMatrixNormSup eX eU sys C := by
  rw [inputMatrixNormSup_def]
  have hnorm_cont := continuousOn_inducedMatrixNorm eX eU hg_cont
  exact le_csSup (hC_compact.image_of_continuousOn hnorm_cont).bddAbove
    (Set.mem_image_of_mem _ hz)

/-- Nonnegativity of `inputMatrixNormSup eX eU sys C` when `C` is nonempty and compact and
`sys.inputMatrix` is continuous on `C`. -/
theorem inputMatrixNormSup_nonneg {n m : ℕ} {X U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eU : (Fin m → ℝ) ≃ₗ[ℝ] U)
    (sys : ControlAffineSystem n m) {C : Set (Fin n → ℝ)}
    (hC_ne : C.Nonempty) (hC_compact : IsCompact C)
    (hg_cont : ContinuousOn sys.inputMatrix C) :
    0 ≤ inputMatrixNormSup eX eU sys C := by
  obtain ⟨z, hz⟩ := hC_ne
  exact (inducedMatrixNorm_nonneg eX eU (sys.inputMatrix z)).trans
    (inducedMatrixNorm_le_inputMatrixNormSup eX eU sys hC_compact hg_cont hz)

end Assumption3AndOsLip

/-! ### 2. Closeness Gain Function and Trajectory Closeness Theorems -/

section ClosenessOfSolutions

/-- Exponential gain factor
`exp (∫_0^t c(τ) dτ) * ∫_0^t exp (- ∫_0^τ c(s) ds) dτ`
governing trajectory closeness under a time-varying one-sided Lipschitz bound `c(t)`. -/
noncomputable def closenessGain (c : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (∫ τ in (0 : ℝ)..t, c τ) * ∫ τ in (0 : ℝ)..t, Real.exp (-(∫ s in (0 : ℝ)..τ, c s))

/-- Definitional unfolding of `closenessGain`. -/
theorem closenessGain_def (c : ℝ → ℝ) (t : ℝ) :
    closenessGain c t =
      Real.exp (∫ τ in (0 : ℝ)..t, c τ) *
        ∫ τ in (0 : ℝ)..t, Real.exp (-(∫ s in (0 : ℝ)..τ, c s)) := by rfl

@[simp, grind =]
theorem closenessGain_zero (c : ℝ → ℝ) : closenessGain c 0 = 0 := by
  simp [closenessGain_def]

/-- Nonnegativity of `closenessGain c t` for `0 ≤ t`. -/
theorem closenessGain_nonneg (c : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ closenessGain c t := by
  rw [closenessGain_def]
  exact mul_nonneg (Real.exp_pos _).le
    (intervalIntegral.integral_nonneg ht fun _ _ ↦ (Real.exp_pos _).le)

/-- Closed-form evaluation `closenessGain (fun _ ↦ 0) t = t` for zero one-sided Lipschitz rate. -/
theorem closenessGain_const_zero (t : ℝ) : closenessGain (fun _ ↦ 0) t = t := by
  simp [closenessGain_def]

/-- Closed-form evaluation `closenessGain (fun _ ↦ c₀) t = (exp (c₀ * t) - 1) / c₀` for nonzero
constant one-sided Lipschitz rate `c₀ ≠ 0`. -/
theorem closenessGain_const_of_ne_zero {c₀ : ℝ} (hc₀ : c₀ ≠ 0) (t : ℝ) :
    closenessGain (fun _ ↦ c₀) t = (Real.exp (c₀ * t) - 1) / c₀ := by
  rw [closenessGain_def]
  have hint1 : (∫ _ in (0 : ℝ)..t, c₀) = c₀ * t := by simp [mul_comm]
  have hint_inner : ∀ τ : ℝ, (∫ _ in (0 : ℝ)..τ, c₀) = c₀ * τ := fun τ ↦ by simp [mul_comm]
  simp_rw [hint1, hint_inner]
  let F : ℝ → ℝ := fun τ ↦ -(Real.exp (-(c₀ * τ)) / c₀)
  have hF_deriv : ∀ τ ∈ Set.uIcc (0 : ℝ) t, HasDerivAt F (Real.exp (-(c₀ * τ))) τ := by
    intro τ _
    have h1 : HasDerivAt (fun r : ℝ ↦ -(c₀ * r)) (-c₀) τ :=
      (((hasDerivAt_id τ).const_mul c₀).neg).congr_deriv (by ring)
    have h2 : HasDerivAt (fun r : ℝ ↦ Real.exp (-(c₀ * r))) (Real.exp (-(c₀ * τ)) * (-c₀)) τ :=
      h1.exp
    have h3 : HasDerivAt F (-(Real.exp (-(c₀ * τ)) * (-c₀) / c₀)) τ :=
      (h2.div_const c₀).neg
    refine h3.congr_deriv ?_
    field_simp [hc₀]
  have hint2 : (∫ τ in (0 : ℝ)..t, Real.exp (-(c₀ * τ))) = F t - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      ((by fun_prop : Continuous fun τ : ℝ ↦ Real.exp (-(c₀ * τ))).intervalIntegrable 0 t)
  rw [hint2]
  dsimp only [F]
  simp only [mul_zero, neg_zero, Real.exp_zero]
  have hexp_prod : Real.exp (c₀ * t) * Real.exp (-(c₀ * t)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  field_simp [hc₀]
  linarith [hexp_prod]

/-- Unified closed-form evaluation of `closenessGain (fun _ ↦ c₀) t` for any constant `c₀ : ℝ`. -/
theorem closenessGain_const (c₀ t : ℝ) :
    closenessGain (fun _ ↦ c₀) t = if c₀ = 0 then t else (Real.exp (c₀ * t) - 1) / c₀ := by
  split_ifs with hc₀
  · subst hc₀; exact closenessGain_const_zero t
  · exact closenessGain_const_of_ne_zero hc₀ t

private lemma hasDerivWithinAt_Ici_of_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {T t s : ℝ} (ht : t ≤ T) (hs : s ∈ Set.Ico 0 t)
    (hf : HasDerivWithinAt f f' (Set.Icc 0 T) s) :
    HasDerivWithinAt f f' (Set.Ici s) s := by
  refine (hf.mono (Set.Icc_subset_Icc_left hs.1)).mono_of_mem_nhdsWithin ?_
  refine mem_of_superset (inter_mem_nhdsWithin (Set.Ici s) (Iio_mem_nhds (hs.2.trans_le ht))) ?_
  exact fun _ hr ↦ ⟨hr.1, hr.2.le⟩

private lemma integratingFactor_gronwall_bound_of_continuous {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {T : ℝ} {c b : ℝ → ℝ} (hc_cont : Continuous c) (hb_cont : Continuous b)
    {y y' : ℝ → X} (hy0 : y 0 = 0)
    (hy_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt y (y' s) (Set.Icc 0 T) s)
    (h_bound : ∀ s ∈ Set.Icc 0 T, NormedSpace.normTangentPos (y s) (y' s) ≤ c s * ‖y s‖ + b s)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖y t‖ ≤
      Real.exp (∫ τ in (0 : ℝ)..t, c τ) *
        ∫ τ in (0 : ℝ)..t, b τ * Real.exp (-(∫ s in (0 : ℝ)..τ, c s)) := by
  let Ψ : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, c r
  let μ : ℝ → ℝ := fun s ↦ Real.exp (-Ψ s)
  let G : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, b r * μ r
  have hΨ_deriv : ∀ s : ℝ, HasDerivAt Ψ (c s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hc_cont.intervalIntegrable 0 s)
      (hc_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hc_cont.continuousAt
  have hμ_deriv : ∀ s : ℝ, HasDerivAt μ (-c s * μ s) s := fun s ↦
    (hΨ_deriv s).neg.exp.congr_deriv (by dsimp [μ]; ring)
  have hμ_cont : Continuous μ := continuous_iff_continuousAt.mpr fun s ↦ (hμ_deriv s).continuousAt
  have hbμ_cont : Continuous (fun r ↦ b r * μ r) := hb_cont.mul hμ_cont
  have hG_deriv : ∀ s : ℝ, HasDerivAt G (b s * μ s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hbμ_cont.intervalIntegrable 0 s)
      (hbμ_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hbμ_cont.continuousAt
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun s ↦ (hG_deriv s).continuousAt
  have hy_cont : ContinuousOn y (Set.Icc 0 T) := fun s hs ↦ (hy_deriv s hs).continuousWithinAt
  let V : ℝ → ℝ := fun s ↦ μ s * ‖y s‖ - G s
  let V' : ℝ → ℝ := fun s ↦
    (-c s * μ s) * ‖y s‖ + μ s * NormedSpace.normTangentPos (y s) (y' s) - b s * μ s
  have hV_cont : ContinuousOn V (Set.Icc 0 t) :=
    (hμ_cont.continuousOn.mul (hy_cont.mono (Set.Icc_subset_Icc_right ht.2)).norm).sub
      hG_cont.continuousOn
  have hV_deriv : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt V (V' s) (Set.Ici s) s := by
    intro s hs
    have hs_icc : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
    have hy_ici : HasDerivWithinAt y (y' s) (Set.Ici s) s :=
      hasDerivWithinAt_Ici_of_Icc ht.2 hs (hy_deriv s hs_icc)
    have hnorm_ici : HasDerivWithinAt (fun r ↦ ‖y r‖)
        (NormedSpace.normTangentPos (y s) (y' s)) (Set.Ici s) s :=
      NormedSpace.hasDerivWithinAt_norm_of_hasDerivWithinAt hy_ici
    exact (((hμ_deriv s).hasDerivWithinAt.mul hnorm_ici).sub (hG_deriv s).hasDerivWithinAt)
  have hV_le : ∀ s ∈ Set.Ico 0 t, V' s ≤ -0 * V s := by
    intro s hs
    have hs_icc : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
    have hmul := mul_le_mul_of_nonneg_left (h_bound s hs_icc) (Real.exp_pos (-Ψ s)).le
    dsimp only [V']
    linarith
  have hV0 : V 0 = 0 := by simp [V, G, hy0]
  have hVt := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) hV_cont hV_deriv hV_le
    ⟨ht.1, le_rfl⟩
  rw [hV0, zero_mul] at hVt
  have hμ_mul_le : μ t * ‖y t‖ ≤ G t := sub_nonpos.mp hVt
  have hexp_mul := mul_le_mul_of_nonneg_left hμ_mul_le (Real.exp_pos (Ψ t)).le
  have hexp_inv : Real.exp (Ψ t) * μ t = 1 := by
    dsimp only [μ]
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc ‖y t‖
    _ = (Real.exp (Ψ t) * μ t) * ‖y t‖ := by rw [hexp_inv, one_mul]
    _ = Real.exp (Ψ t) * (μ t * ‖y t‖) := by ring
    _ ≤ Real.exp (Ψ t) * G t := hexp_mul

private lemma integratingFactor_gronwall_bound {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {T : ℝ} {c b : ℝ → ℝ}
    (hc_cont : ContinuousOn c (Set.Icc 0 T)) (hb_cont : ContinuousOn b (Set.Icc 0 T))
    {y y' : ℝ → X} (hy0 : y 0 = 0)
    (hy_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt y (y' s) (Set.Icc 0 T) s)
    (h_bound : ∀ s ∈ Set.Icc 0 T, NormedSpace.normTangentPos (y s) (y' s) ≤ c s * ‖y s‖ + b s)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖y t‖ ≤
      Real.exp (∫ τ in (0 : ℝ)..t, c τ) *
        ∫ τ in (0 : ℝ)..t, b τ * Real.exp (-(∫ s in (0 : ℝ)..τ, c s)) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  let clamp : ℝ → ℝ := fun s ↦ max 0 (min T s)
  have hclamp_cont : Continuous clamp := by
    change Continuous fun s : ℝ ↦ max 0 (min T s)
    fun_prop
  have hclamp_mem : ∀ s : ℝ, clamp s ∈ Set.Icc 0 T := fun s ↦
    ⟨le_max_left 0 (min T s), max_le hT (min_le_left T s)⟩
  have hclamp_eq : ∀ s ∈ Set.Icc 0 T, clamp s = s := fun s hs ↦ by
    dsimp only [clamp]
    rw [min_eq_right hs.2, max_eq_right hs.1]
  let cExt : ℝ → ℝ := fun s ↦ c (clamp s)
  let bExt : ℝ → ℝ := fun s ↦ b (clamp s)
  have hcExt_cont : Continuous cExt := hc_cont.comp_continuous hclamp_cont hclamp_mem
  have hbExt_cont : Continuous bExt := hb_cont.comp_continuous hclamp_cont hclamp_mem
  have h_bound_ext : ∀ s ∈ Set.Icc 0 T,
      NormedSpace.normTangentPos (y s) (y' s) ≤ cExt s * ‖y s‖ + bExt s := by
    intro s hs
    simpa only [cExt, bExt, hclamp_eq s hs] using h_bound s hs
  have hgron := integratingFactor_gronwall_bound_of_continuous hcExt_cont hbExt_cont hy0 hy_deriv
    h_bound_ext ht
  have huIcc_t : Set.uIcc 0 t ⊆ Set.Icc 0 T := by
    rw [Set.uIcc_of_le ht.1]
    exact Set.Icc_subset_Icc_right ht.2
  have hint_c : (∫ τ in (0 : ℝ)..t, cExt τ) = ∫ τ in (0 : ℝ)..t, c τ :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      dsimp only [cExt]
      rw [hclamp_eq τ (huIcc_t hτ)]
  have hint_b :
      (∫ τ in (0 : ℝ)..t, bExt τ * Real.exp (-(∫ s in (0 : ℝ)..τ, cExt s))) =
        ∫ τ in (0 : ℝ)..t, b τ * Real.exp (-(∫ s in (0 : ℝ)..τ, c s)) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτ_icc : τ ∈ Set.Icc 0 T := huIcc_t hτ
    have huIcc_τ : Set.uIcc 0 τ ⊆ Set.Icc 0 T := by
      rw [Set.uIcc_of_le hτ_icc.1]
      exact Set.Icc_subset_Icc_right hτ_icc.2
    have hinner : (∫ s in (0 : ℝ)..τ, cExt s) = ∫ s in (0 : ℝ)..τ, c s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        dsimp only [cExt]
        rw [hclamp_eq s (huIcc_τ hs)]
    dsimp only [bExt]
    rw [hclamp_eq τ hτ_icc, hinner]
  rwa [hint_c, hint_b] at hgron

/-- **Trajectory closeness bound (closed-loop one-sided Lipschitz form)**: if the FNN-controlled
vector field has normed one-sided Lipschitz constant at most `c(t)` on `C`, `‖eU (N_nn - v)‖ ≤ M_C`
on `C`, and `inducedMatrixNorm eX eU (g(z)) ≤ L_g` on `C`, then trajectories starting at the same
initial state and remaining in `C` on `[0, T]` satisfy
`‖eX (x(t) - x_nn(t))‖ ≤ L_g * M_C * closenessGain c t`. -/
theorem closeness_of_solutions_osLip {n m N L : ℕ} {X U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (sys : ControlAffineSystem n m) (κ : (Fin n → ℝ) → (Fin m → ℝ))
    (h : Fin N → (Fin n → ℝ) → ℝ) (α : Fin N → ℝ → ℝ)
    (ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ) (N_nn : (Fin n → ℝ) → (Fin m → ℝ))
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eU : (Fin m → ℝ) ≃ₗ[ℝ] U)
    {C : Set (Fin n → ℝ)} {T M_C L_g : ℝ}
    (hMC : ∀ z ∈ C, ‖eU (N_nn z - cbfFilter sys κ h α ℓ z)‖ ≤ M_C)
    (hLg : ∀ z ∈ C, inducedMatrixNorm eX eU (sys.inputMatrix z) ≤ L_g)
    {c : ℝ → ℝ} (hc_cont : ContinuousOn c (Set.Icc 0 T))
    (hc_osLip : ∀ t ∈ Set.Icc 0 T,
      normedOsLipOn eX (nnControlledField (sys.nominalField κ) sys.inputMatrix N_nn) C ≤
        (c t : EReal))
    {x x_nn : ℝ → (Fin n → ℝ)} (hx0 : x 0 = x_nn 0)
    (hx_mem : ∀ t ∈ Set.Icc 0 T, x t ∈ C)
    (hxnn_mem : ∀ t ∈ Set.Icc 0 T, x_nn t ∈ C)
    (hx_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt x (filteredField sys κ h α ℓ (x t)) (Set.Icc 0 T) t)
    (hxnn_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt x_nn
        (nnControlledField (sys.nominalField κ) sys.inputMatrix N_nn (x_nn t)) (Set.Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖eX (x t - x_nn t)‖ ≤ L_g * M_C * closenessGain c t := by
  let φ : (Fin n → ℝ) ≃L[ℝ] X := linearEquivCLM eX
  let F_fs : (Fin n → ℝ) → (Fin n → ℝ) := filteredField sys κ h α ℓ
  let F_nn : (Fin n → ℝ) → (Fin n → ℝ) :=
    nnControlledField (sys.nominalField κ) sys.inputMatrix N_nn
  let y : ℝ → X := fun s ↦ φ (x s - x_nn s)
  let y' : ℝ → X := fun s ↦ φ (F_fs (x s) - F_nn (x_nn s))
  have hy0 : y 0 = 0 := by simp [y, hx0]
  have hy_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt y (y' s) (Set.Icc 0 T) s := fun s hs ↦
    φ.hasFDerivAt.comp_hasDerivWithinAt s ((hx_deriv s hs).sub (hxnn_deriv s hs))
  have h_bound : ∀ s ∈ Set.Icc 0 T,
      NormedSpace.normTangentPos (y s) (y' s) ≤ c s * ‖y s‖ + L_g * M_C := by
    intro s hs
    have hsplit : F_fs (x s) - F_nn (x_nn s) =
        (F_nn (x s) - F_nn (x_nn s)) +
          sys.inputMatrix (x s) *ᵥ (cbfFilter sys κ h α ℓ (x s) - N_nn (x s)) := by
      dsimp only [F_fs, F_nn]
      rw [filteredField_apply, nnControlledField_def, nnControlledField_def, Matrix.mulVec_sub]
      abel
    have hy'_eq : y' s =
        φ (F_nn (x s) - F_nn (x_nn s)) +
          φ (sys.inputMatrix (x s) *ᵥ (cbfFilter sys κ h α ℓ (x s) - N_nn (x s))) := by
      dsimp only [y']
      rw [hsplit, map_add]
    have h1 := normedOsLipOn_le_coe_iff.mp (hc_osLip s hs) (x s) (hx_mem s hs)
      (x_nn s) (hxnn_mem s hs)
    have herr_symm : ‖eU (cbfFilter sys κ h α ℓ (x s) - N_nn (x s))‖ =
        ‖eU (N_nn (x s) - cbfFilter sys κ h α ℓ (x s))‖ := by
      rw [← neg_sub, map_neg, norm_neg]
    have hLg_nonneg : 0 ≤ L_g :=
      (inducedMatrixNorm_nonneg eX eU (sys.inputMatrix (x s))).trans (hLg (x s) (hx_mem s hs))
    have h2 :
        ‖φ (sys.inputMatrix (x s) *ᵥ (cbfFilter sys κ h α ℓ (x s) - N_nn (x s)))‖ ≤ L_g * M_C := by
      rw [linearEquivCLM_apply]
      refine (norm_eX_mulVec_le eX eU (sys.inputMatrix (x s)) _).trans ?_
      rw [herr_symm]
      exact mul_le_mul (hLg (x s) (hx_mem s hs)) (hMC (x s) (hx_mem s hs)) (norm_nonneg _)
        hLg_nonneg
    rw [hy'_eq]
    have htan_add := NormedSpace.normTangentPos_add_le (y s)
      (φ (F_nn (x s) - F_nn (x_nn s)))
      (φ (sys.inputMatrix (x s) *ᵥ (cbfFilter sys κ h α ℓ (x s) - N_nn (x s))))
    have htan_norm := NormedSpace.normTangentPos_le_norm (y s)
      (φ (sys.inputMatrix (x s) *ᵥ (cbfFilter sys κ h α ℓ (x s) - N_nn (x s))))
    linarith
  have hgron := integratingFactor_gronwall_bound hc_cont continuousOn_const hy0 hy_deriv h_bound ht
  have hint_const :
      (∫ τ in (0 : ℝ)..t, (L_g * M_C) * Real.exp (-(∫ s in (0 : ℝ)..τ, c s))) =
        (L_g * M_C) * ∫ τ in (0 : ℝ)..t, Real.exp (-(∫ s in (0 : ℝ)..τ, c s)) :=
    intervalIntegral.integral_const_mul (L_g * M_C) _
  rw [hint_const, ← mul_assoc, mul_comm (Real.exp _) (L_g * M_C), mul_assoc,
    ← closenessGain_def] at hgron
  simpa only [y, φ, linearEquivCLM_apply] using hgron

/-- Corollary combining `SatisfiesAssumption3`, `exists_inducedMatrixNorm_bound_of_isCompact`,
and `closeness_of_solutions_osLip` on a compact set `C`. -/
theorem closeness_of_solutions_osLip_of_assumption3 {n m N L : ℕ} {X U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (sys : ControlAffineSystem n m) (κ : (Fin n → ℝ) → (Fin m → ℝ))
    (h : Fin N → (Fin n → ℝ) → ℝ) (α : Fin N → ℝ → ℝ)
    (ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ) (N_nn : (Fin n → ℝ) → (Fin m → ℝ))
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eU : (Fin m → ℝ) ≃ₗ[ℝ] U)
    (hA3 : SatisfiesAssumption3 sys κ h α ℓ N_nn)
    {C : Set (Fin n → ℝ)} (hC : IsCompact C) (hg_cont : ContinuousOn sys.inputMatrix C)
    {T : ℝ} {c : ℝ → ℝ} (hc_cont : ContinuousOn c (Set.Icc 0 T))
    (hc_osLip : ∀ t ∈ Set.Icc 0 T,
      normedOsLipOn eX (nnControlledField (sys.nominalField κ) sys.inputMatrix N_nn) C ≤
        (c t : EReal))
    {x x_nn : ℝ → (Fin n → ℝ)} (hx0 : x 0 = x_nn 0)
    (hx_mem : ∀ t ∈ Set.Icc 0 T, x t ∈ C)
    (hxnn_mem : ∀ t ∈ Set.Icc 0 T, x_nn t ∈ C)
    (hx_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt x (filteredField sys κ h α ℓ (x t)) (Set.Icc 0 T) t)
    (hxnn_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt x_nn
        (nnControlledField (sys.nominalField κ) sys.inputMatrix N_nn (x_nn t)) (Set.Icc 0 T) t) :
    ∃ L_g M_C : ℝ, 0 ≤ L_g ∧ 0 ≤ M_C ∧
      (∀ z ∈ C, inducedMatrixNorm eX eU (sys.inputMatrix z) ≤ L_g) ∧
      (∀ z ∈ C, ‖eU (N_nn z - cbfFilter sys κ h α ℓ z)‖ ≤ M_C) ∧
      ∀ t ∈ Set.Icc 0 T, ‖eX (x t - x_nn t)‖ ≤ L_g * M_C * closenessGain c t := by
  obtain ⟨M_C, hMC_nonneg, hMC⟩ := hA3.exists_bound eU hC
  obtain ⟨L_g, hLg_nonneg, hLg⟩ := exists_inducedMatrixNorm_bound_of_isCompact eX eU hC hg_cont
  exact ⟨L_g, M_C, hLg_nonneg, hMC_nonneg, hLg, hMC, fun t ht ↦
    closeness_of_solutions_osLip sys κ h α ℓ N_nn eX eU hMC hLg hc_cont hc_osLip hx0
      hx_mem hxnn_mem hx_deriv hxnn_deriv ht⟩

/-- **Global forward-time trajectory closeness bound (`∀ t ≥ 0`)**: on a compact set `C` containing
both global forward trajectories `x` and `x_nn` with `x 0 = x_nn 0`,
`‖eX (x t - x_nn t)‖ ≤ inputMatrixNormSup eX eU sys C * M_C * closenessGain c t` holds for all
`t ≥ 0`. -/
theorem closeness_of_solutions_nonneg {n m N L : ℕ} {X U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (sys : ControlAffineSystem n m) (κ : (Fin n → ℝ) → (Fin m → ℝ))
    (h : Fin N → (Fin n → ℝ) → ℝ) (α : Fin N → ℝ → ℝ)
    (ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ) (N_nn : (Fin n → ℝ) → (Fin m → ℝ))
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eU : (Fin m → ℝ) ≃ₗ[ℝ] U)
    {C : Set (Fin n → ℝ)} (hC_compact : IsCompact C) (hg_cont : ContinuousOn sys.inputMatrix C)
    {M_C : ℝ} (hMC : ∀ z ∈ C, ‖eU (N_nn z - cbfFilter sys κ h α ℓ z)‖ ≤ M_C)
    {c : ℝ → ℝ} (hc_cont : ContinuousOn c (Set.Ici 0))
    (hc_osLip : ∀ t ≥ 0,
      normedOsLipOn eX (nnControlledField (sys.nominalField κ) sys.inputMatrix N_nn) C ≤
        (c t : EReal))
    {x x_nn : ℝ → (Fin n → ℝ)} (hx0 : x 0 = x_nn 0)
    (hx_mem : ∀ t ∈ Set.Ici 0, x t ∈ C)
    (hxnn_mem : ∀ t ∈ Set.Ici 0, x_nn t ∈ C)
    (hx_deriv : ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt x (filteredField sys κ h α ℓ (x t)) (Set.Ici 0) t)
    (hxnn_deriv : ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt x_nn
        (nnControlledField (sys.nominalField κ) sys.inputMatrix N_nn (x_nn t)) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖eX (x t - x_nn t)‖ ≤ inputMatrixNormSup eX eU sys C * M_C * closenessGain c t :=
  closeness_of_solutions_osLip sys κ h α ℓ N_nn eX eU hMC
    (fun _ hz ↦ inducedMatrixNorm_le_inputMatrixNormSup eX eU sys hC_compact hg_cont hz)
    (hc_cont.mono Set.Icc_subset_Ici_self)
    (fun s hs ↦ hc_osLip s hs.1) hx0
    (fun s hs ↦ hx_mem s hs.1) (fun s hs ↦ hxnn_mem s hs.1)
    (fun s hs ↦ (hx_deriv s hs.1).mono Set.Icc_subset_Ici_self)
    (fun s hs ↦ (hxnn_deriv s hs.1).mono Set.Icc_subset_Ici_self)
    ⟨ht, le_rfl⟩

/-- **Global forward-time trajectory closeness under `SatisfiesAssumption3` (`∀ t ≥ 0`)**: combines
`SatisfiesAssumption3` and `closeness_of_solutions_nonneg` on a compact set `C`. -/
theorem closeness_of_solutions_nonneg_of_assumption3 {n m N L : ℕ} {X U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (sys : ControlAffineSystem n m) (κ : (Fin n → ℝ) → (Fin m → ℝ))
    (h : Fin N → (Fin n → ℝ) → ℝ) (α : Fin N → ℝ → ℝ)
    (ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ) (N_nn : (Fin n → ℝ) → (Fin m → ℝ))
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eU : (Fin m → ℝ) ≃ₗ[ℝ] U)
    (hA3 : SatisfiesAssumption3 sys κ h α ℓ N_nn)
    {C : Set (Fin n → ℝ)} (hC_compact : IsCompact C) (hg_cont : ContinuousOn sys.inputMatrix C)
    {c : ℝ → ℝ} (hc_cont : ContinuousOn c (Set.Ici 0))
    (hc_osLip : ∀ t ≥ 0,
      normedOsLipOn eX (nnControlledField (sys.nominalField κ) sys.inputMatrix N_nn) C ≤
        (c t : EReal))
    {x x_nn : ℝ → (Fin n → ℝ)} (hx0 : x 0 = x_nn 0)
    (hx_mem : ∀ t ∈ Set.Ici 0, x t ∈ C)
    (hxnn_mem : ∀ t ∈ Set.Ici 0, x_nn t ∈ C)
    (hx_deriv : ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt x (filteredField sys κ h α ℓ (x t)) (Set.Ici 0) t)
    (hxnn_deriv : ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt x_nn
        (nnControlledField (sys.nominalField κ) sys.inputMatrix N_nn (x_nn t)) (Set.Ici 0) t) :
    ∃ M_C : ℝ, 0 ≤ M_C ∧
      (∀ z ∈ C, ‖eU (N_nn z - cbfFilter sys κ h α ℓ z)‖ ≤ M_C) ∧
      ∀ t ≥ 0, ‖eX (x t - x_nn t)‖ ≤ inputMatrixNormSup eX eU sys C * M_C * closenessGain c t := by
  obtain ⟨M_C, hMC_nonneg, hMC⟩ := hA3.exists_bound eU hC_compact
  exact ⟨M_C, hMC_nonneg, hMC, fun _ ht ↦
    closeness_of_solutions_nonneg sys κ h α ℓ N_nn eX eU hC_compact hg_cont hMC hc_cont hc_osLip
      hx0 hx_mem hxnn_mem hx_deriv hxnn_deriv ht⟩

/-- **Trajectory closeness bound (CROWN affine + residual form)**: if `N_nn` is approximated on `C`
by `C_mat(t) z + d₀(t)` within error `δ(t)` in the `eU`-norm and the affine-substituted field
`z ↦ f̃(z) + g(z)(C_mat(t) z + d₀(t))` has normed one-sided Lipschitz constant at most `c(t)` on
`C`, then trajectories in `C` satisfy the perturbed closeness integral bound with
`L_g * (M_C + 2 * δ(τ))` inside the integral. -/
theorem closeness_of_solutions_crown {n m N L : ℕ} {X U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (sys : ControlAffineSystem n m) (κ : (Fin n → ℝ) → (Fin m → ℝ))
    (h : Fin N → (Fin n → ℝ) → ℝ) (α : Fin N → ℝ → ℝ)
    (ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ) (N_nn : (Fin n → ℝ) → (Fin m → ℝ))
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eU : (Fin m → ℝ) ≃ₗ[ℝ] U)
    {C : Set (Fin n → ℝ)} {T M_C L_g : ℝ}
    (hMC : ∀ z ∈ C, ‖eU (N_nn z - cbfFilter sys κ h α ℓ z)‖ ≤ M_C)
    (hLg : ∀ z ∈ C, inducedMatrixNorm eX eU (sys.inputMatrix z) ≤ L_g)
    (C_mat : ℝ → Matrix (Fin m) (Fin n) ℝ) (d₀ : ℝ → (Fin m → ℝ))
    {δ : ℝ → ℝ} (hδ_cont : ContinuousOn δ (Set.Icc 0 T))
    (hδ : ∀ t ∈ Set.Icc 0 T, ∀ z ∈ C, ‖eU (N_nn z - (C_mat t *ᵥ z + d₀ t))‖ ≤ δ t)
    {c : ℝ → ℝ} (hc_cont : ContinuousOn c (Set.Icc 0 T))
    (hc_osLip : ∀ t ∈ Set.Icc 0 T,
      normedOsLipOn eX
        (fun z ↦ sys.nominalField κ z + sys.inputMatrix z *ᵥ (C_mat t *ᵥ z + d₀ t)) C ≤
        (c t : EReal))
    {x x_nn : ℝ → (Fin n → ℝ)} (hx0 : x 0 = x_nn 0)
    (hx_mem : ∀ t ∈ Set.Icc 0 T, x t ∈ C)
    (hxnn_mem : ∀ t ∈ Set.Icc 0 T, x_nn t ∈ C)
    (hx_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt x (filteredField sys κ h α ℓ (x t)) (Set.Icc 0 T) t)
    (hxnn_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt x_nn
        (nnControlledField (sys.nominalField κ) sys.inputMatrix N_nn (x_nn t)) (Set.Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖eX (x t - x_nn t)‖ ≤
      Real.exp (∫ τ in (0 : ℝ)..t, c τ) *
        ∫ τ in (0 : ℝ)..t, L_g * (M_C + 2 * δ τ) * Real.exp (-(∫ s in (0 : ℝ)..τ, c s)) := by
  let φ : (Fin n → ℝ) ≃L[ℝ] X := linearEquivCLM eX
  let F_fs : (Fin n → ℝ) → (Fin n → ℝ) := filteredField sys κ h α ℓ
  let F_nn : (Fin n → ℝ) → (Fin n → ℝ) :=
    nnControlledField (sys.nominalField κ) sys.inputMatrix N_nn
  let y : ℝ → X := fun s ↦ φ (x s - x_nn s)
  let y' : ℝ → X := fun s ↦ φ (F_fs (x s) - F_nn (x_nn s))
  have hy0 : y 0 = 0 := by simp [y, hx0]
  have hy_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt y (y' s) (Set.Icc 0 T) s := fun s hs ↦
    φ.hasFDerivAt.comp_hasDerivWithinAt s ((hx_deriv s hs).sub (hxnn_deriv s hs))
  have h_bound : ∀ s ∈ Set.Icc 0 T,
      NormedSpace.normTangentPos (y s) (y' s) ≤ c s * ‖y s‖ + L_g * (M_C + 2 * δ s) := by
    intro s hs
    let A_s : (Fin n → ℝ) → (Fin n → ℝ) :=
      fun z ↦ sys.nominalField κ z + sys.inputMatrix z *ᵥ (C_mat s *ᵥ z + d₀ s)
    let r_x : Fin n → ℝ :=
      sys.inputMatrix (x s) *ᵥ (cbfFilter sys κ h α ℓ (x s) - N_nn (x s))
    let r_aff1 : Fin n → ℝ :=
      sys.inputMatrix (x s) *ᵥ (N_nn (x s) - (C_mat s *ᵥ x s + d₀ s))
    let r_aff2 : Fin n → ℝ :=
      sys.inputMatrix (x_nn s) *ᵥ (N_nn (x_nn s) - (C_mat s *ᵥ x_nn s + d₀ s))
    have hsplit : F_fs (x s) - F_nn (x_nn s) =
        (A_s (x s) - A_s (x_nn s)) + (r_x + r_aff1 - r_aff2) := by
      dsimp only [F_fs, F_nn, A_s, r_x, r_aff1, r_aff2]
      rw [filteredField_apply, nnControlledField_def, Matrix.mulVec_sub, Matrix.mulVec_sub,
        Matrix.mulVec_sub]
      abel
    have hy'_eq : y' s = φ (A_s (x s) - A_s (x_nn s)) + φ (r_x + r_aff1 - r_aff2) := by
      dsimp only [y']; rw [hsplit, map_add]
    have h1 := normedOsLipOn_le_coe_iff.mp (hc_osLip s hs) (x s) (hx_mem s hs)
      (x_nn s) (hxnn_mem s hs)
    have hLg_nonneg : 0 ≤ L_g :=
      (inducedMatrixNorm_nonneg eX eU (sys.inputMatrix (x s))).trans (hLg (x s) (hx_mem s hs))
    have hrx : ‖φ r_x‖ ≤ L_g * M_C := by
      rw [linearEquivCLM_apply]
      refine (norm_eX_mulVec_le eX eU (sys.inputMatrix (x s)) _).trans ?_
      have herr_symm : ‖eU (cbfFilter sys κ h α ℓ (x s) - N_nn (x s))‖ =
          ‖eU (N_nn (x s) - cbfFilter sys κ h α ℓ (x s))‖ := by
        rw [← neg_sub, map_neg, norm_neg]
      rw [herr_symm]
      exact mul_le_mul (hLg (x s) (hx_mem s hs)) (hMC (x s) (hx_mem s hs)) (norm_nonneg _)
        hLg_nonneg
    have hra1 : ‖φ r_aff1‖ ≤ L_g * δ s := by
      rw [linearEquivCLM_apply]
      refine (norm_eX_mulVec_le eX eU (sys.inputMatrix (x s)) _).trans ?_
      exact mul_le_mul (hLg (x s) (hx_mem s hs)) (hδ s hs (x s) (hx_mem s hs)) (norm_nonneg _)
        hLg_nonneg
    have hra2 : ‖φ r_aff2‖ ≤ L_g * δ s := by
      rw [linearEquivCLM_apply]
      refine (norm_eX_mulVec_le eX eU (sys.inputMatrix (x_nn s)) _).trans ?_
      exact mul_le_mul (hLg (x_nn s) (hxnn_mem s hs)) (hδ s hs (x_nn s) (hxnn_mem s hs))
        (norm_nonneg _) hLg_nonneg
    have hrem : ‖φ (r_x + r_aff1 - r_aff2)‖ ≤ L_g * (M_C + 2 * δ s) := by
      rw [map_sub, map_add]
      have htri1 := norm_sub_le (φ r_x + φ r_aff1) (φ r_aff2)
      have htri2 := norm_add_le (φ r_x) (φ r_aff1)
      linarith
    rw [hy'_eq]
    have htan_add := NormedSpace.normTangentPos_add_le (y s)
      (φ (A_s (x s) - A_s (x_nn s))) (φ (r_x + r_aff1 - r_aff2))
    have htan_norm := NormedSpace.normTangentPos_le_norm (y s) (φ (r_x + r_aff1 - r_aff2))
    linarith
  have hgron_cont : ContinuousOn (fun τ : ℝ ↦ L_g * (M_C + 2 * δ τ)) (Set.Icc 0 T) :=
    continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul hδ_cont))
  have hgron := integratingFactor_gronwall_bound hc_cont hgron_cont hy0 hy_deriv h_bound ht
  simpa only [y, φ, linearEquivCLM_apply] using hgron

/-- Zero-residual specialization of `closeness_of_solutions_crown`: when `N_nn` agrees with the
affine map `C_mat(t) z + d₀(t)` on `C`, the closeness bound reduces to
`L_g * M_C * closenessGain c t`. -/
theorem closeness_of_solutions_crown_zero_residual {n m N L : ℕ} {X U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (sys : ControlAffineSystem n m) (κ : (Fin n → ℝ) → (Fin m → ℝ))
    (h : Fin N → (Fin n → ℝ) → ℝ) (α : Fin N → ℝ → ℝ)
    (ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ) (N_nn : (Fin n → ℝ) → (Fin m → ℝ))
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eU : (Fin m → ℝ) ≃ₗ[ℝ] U)
    {C : Set (Fin n → ℝ)} {T M_C L_g : ℝ}
    (hMC : ∀ z ∈ C, ‖eU (N_nn z - cbfFilter sys κ h α ℓ z)‖ ≤ M_C)
    (hLg : ∀ z ∈ C, inducedMatrixNorm eX eU (sys.inputMatrix z) ≤ L_g)
    (C_mat : ℝ → Matrix (Fin m) (Fin n) ℝ) (d₀ : ℝ → (Fin m → ℝ))
    (haff : ∀ t ∈ Set.Icc 0 T, ∀ z ∈ C, N_nn z = C_mat t *ᵥ z + d₀ t)
    {c : ℝ → ℝ} (hc_cont : ContinuousOn c (Set.Icc 0 T))
    (hc_osLip : ∀ t ∈ Set.Icc 0 T,
      normedOsLipOn eX
        (fun z ↦ sys.nominalField κ z + sys.inputMatrix z *ᵥ (C_mat t *ᵥ z + d₀ t)) C ≤
        (c t : EReal))
    {x x_nn : ℝ → (Fin n → ℝ)} (hx0 : x 0 = x_nn 0)
    (hx_mem : ∀ t ∈ Set.Icc 0 T, x t ∈ C)
    (hxnn_mem : ∀ t ∈ Set.Icc 0 T, x_nn t ∈ C)
    (hx_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt x (filteredField sys κ h α ℓ (x t)) (Set.Icc 0 T) t)
    (hxnn_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt x_nn
        (nnControlledField (sys.nominalField κ) sys.inputMatrix N_nn (x_nn t)) (Set.Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖eX (x t - x_nn t)‖ ≤ L_g * M_C * closenessGain c t := by
  have hδ : ∀ s ∈ Set.Icc 0 T, ∀ z ∈ C, ‖eU (N_nn z - (C_mat s *ᵥ z + d₀ s))‖ ≤ (0 : ℝ) := by
    intro s hs z hz; rw [haff s hs z hz, sub_self, map_zero, norm_zero]
  have hbound := closeness_of_solutions_crown sys κ h α ℓ N_nn eX eU hMC hLg C_mat d₀
    continuousOn_const hδ hc_cont hc_osLip hx0 hx_mem hxnn_mem hx_deriv hxnn_deriv ht
  have hsimp :
      (∫ τ in (0 : ℝ)..t, L_g * (M_C + 2 * (0 : ℝ)) * Real.exp (-(∫ s in (0 : ℝ)..τ, c s))) =
        (L_g * M_C) * ∫ τ in (0 : ℝ)..t, Real.exp (-(∫ s in (0 : ℝ)..τ, c s)) := by
    have heq : (fun τ : ℝ ↦ L_g * (M_C + 2 * (0 : ℝ)) * Real.exp (-(∫ s in (0 : ℝ)..τ, c s))) =
        fun τ : ℝ ↦ (L_g * M_C) * Real.exp (-(∫ s in (0 : ℝ)..τ, c s)) := by
      ext τ; ring
    rw [heq, intervalIntegral.integral_const_mul]
  rw [hsimp, ← mul_assoc, mul_comm (Real.exp _) (L_g * M_C), mul_assoc,
    ← closenessGain_def] at hbound
  exact hbound

end ClosenessOfSolutions

end Papers.arxiv_2504_08249
