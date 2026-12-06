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

public import Papers.arxiv_2505_11103.LoveWaveSetup
public import Papers.arxiv_2505_11103.RiccatiAnalysis
public import Papers.arxiv_2505_11103.ClassicalLimit

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Full 3D Love-Wave Reconstruction and Coupled Cosserat Existence Theorem

This module bridges the Riccati secular analysis of `RiccatiAnalysis` with the 3D half-space
continuum setup of `LoveWaveSetup` and the decoupled limit of `ClassicalLimit` for
`arXiv:2505.11103v2`, proved under standard Lean axioms.

## Main declarations

- **Full 3D Love-wave reconstruction (Eqs. (3.1), (3.2), (2.6), (4.32))**:
  `thm_love_wave_3d_solution`, `thm_love_wave_3d_from_secular_root`: starting from any subsonic
  speed `0 ≤ v < limitingSpeed M k` (`0 < k`) and nonzero amplitude `y₀ ∈ ker(𝓜_v)`, constructs
  the 3D displacement `u` and microrotation `ϑ` on `loveHalfSpace` (`x₂ ≥ 0`), proving:
  1. spatial `C²` regularity,
  2. satisfaction of the reduced Love PDE (Eq. (3.8)), reduced traction-free boundary condition
     (Eq. (3.9)), and asymptotic depth decay (Eq. (3.2), `SatisfiesLoveAsymptoticDecay`)
     of displacements, microrotations, and stresses `(σ₁₃, σ₂₃, m₃₃)`,
  3. satisfaction of the full 3D Cosserat PDE (Eq. (2.6)) on `loveHalfSpace` and 3D
     traction-free boundary condition (Eq. (3.1)) on `loveBoundary` (`x₂ = 0`), and
  4. non-triviality on the free surface `x₂ = 0`.
- **Coupled Cosserat Love-wave existence and Part 3(d) witnesses**:
  `coupledWitnessMaterial`, `exists_coupled_cosserat_unique_love_wave_and_not_posDef`,
  `exists_waveOnly_impedance_zero_not_posDef`:
  proves by parametric continuity around `decoupledWitnessMaterial` (`μ_c = 0`) that there exists
  a strictly positive-energy coupled Cosserat material (`HasPositiveInertia`, `HasPositiveEnergy`,
  `HasWaveConditions`, `0 < μ_c`) at `k = 1` that admits a **unique** subsonic Love wave
  `v_* ∈ (0, limitingSpeed M 1)` solving `\det 𝓜_v = 0` (with full 3D solution), while
  `𝓜_{v₁}` fails to be positive definite at `v₁ = 173 / 100 ∈ (v_*, limitingSpeed M 1)`; and
  exhibits a coupled material satisfying Eq. (2.11) (`HasWaveConditions`) and
  `HasPositiveInertia` where even `𝓜₀` fails to be positive definite.
- **Decoupled `μ_c = 0` macro-displacement vanishing (`lines 1104, 1160, 1210`)**:
  `thm_decoupled_love_wave_u3_eq_zero`,
  `exists_decoupled_cosserat_unique_love_wave_with_u3_eq_zero`: proves that at `μ_c = 0`, any
  subsonic kernel amplitude `y₀ ∈ ker(𝓜_v)` satisfies `y₀ 0 = 0` and forces `loveWaveU3 ≡ 0`
  identically on `ℝ³`, and exhibits `decoupledWitnessMaterial` where a unique subsonic root
  `v_* ∈ (0, \widehat{v})` exists with nontrivial surface microrotation `(ϑ₁, ϑ₂)` yet `u₃ ≡ 0`.

## Formalization Notes

1. **Theorem 4.4(3)(d) & 4.4(4) (`arXiv:2505.11103v2`, lines 780, 782–787)**:
   `exists_coupled_cosserat_unique_love_wave_and_not_posDef` provides a concrete coupled Cosserat
   material satisfying all strict positive-definiteness conditions Eq. (2.4) where a unique
   subsonic Love wave exists (`v_* ∈ (0, \widehat{v})`) and `𝓜_v` has a strictly negative
   eigenvalue on `(v_*, \widehat{v})`, refuting the claim in Theorem 4.4(3)(d) that `𝓜_v` is
   positive definite for all `0 ≤ v < \widehat{v}`. In addition,
   `exists_waveOnly_impedance_zero_not_posDef` shows that under Eq. (2.11) alone (`α₁ < 0`),
   even `𝓜₀` need not be positive definite.
2. **Macroscopic displacement `u₃` in the decoupled limit `μ_c = 0` (`arXiv:2505.11103v2`,
   Section 6, lines 1104, 1160, 1210)**: When `μ_c = 0`, the macroscopic displacement `u₃`
   decouples completely from `(ϑ₁, ϑ₂)` and vanishes identically
   (`thm_decoupled_love_wave_u3_eq_zero`,
   `exists_decoupled_cosserat_unique_love_wave_with_u3_eq_zero`), contrary to the claim that a
   microstructural secular root produces a non-zero macro-displacement `u₃` even at `μ_c = 0`.
-/

public section

namespace Papers.arxiv_2505_11103

open Filter Matrix Topology
open scoped Matrix ComplexOrder

/-! ### 1. Full 3D Cosserat Love-Wave Reconstruction (Eqs. (3.1), (3.2), (2.6)) -/

/-- From any subsonic speed `0 ≤ v < limitingSpeed M k` (`0 < k`) and nonzero kernel vector
`y₀ ≠ 0` of `loveImpedanceMatrix M k v`, the reconstructed fields `(u₃, ϑ₁, ϑ₂)` satisfy
`SatisfiesLovePDE`, `SatisfiesLoveBC`, `SatisfiesLoveAsymptoticDecay` (Eq. (3.2)),
non-triviality on `x₂ = 0`, and their 3D embeddings satisfy `SatisfiesCosseratPDE` (Eq. (2.6))
on `loveHalfSpace` and `SatisfiesTractionFreeBC` (Eq. (3.1)) on `loveBoundary`. -/
theorem thm_love_wave_3d_solution {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hW : M.HasWaveConditions) {k v : ℝ} (hk : 0 < k)
    (hv0 : 0 ≤ v) (hv : v < limitingSpeed M k) {y₀ : Fin 3 → ℂ} (hy₀ : y₀ ≠ 0)
    (hker : loveImpedanceMatrix M k v *ᵥ y₀ = 0) :
    let u₃ := loveWaveU3 M k v y₀
    let ϑ₁ := loveWaveTheta1 M k v y₀
    let ϑ₂ := loveWaveTheta2 M k v y₀
    SatisfiesLovePDE M u₃ ϑ₁ ϑ₂ ∧
    SatisfiesLoveBC M u₃ ϑ₁ ϑ₂ ∧
    SatisfiesLoveAsymptoticDecay M u₃ ϑ₁ ϑ₂ ∧
    SatisfiesCosseratPDE M (loveDisplacementField u₃)
      (loveMicrorotationField (-ϑ₁) (-ϑ₂)) loveHalfSpace ∧
    SatisfiesTractionFreeBC (loveForceStress M u₃ ϑ₁ ϑ₂) (loveCoupleStress M ϑ₁ ϑ₂) ∧
    (∃ x₁ t : ℝ, u₃ x₁ 0 t ≠ 0 ∨ ϑ₁ x₁ 0 t ≠ 0 ∨ ϑ₂ x₁ 0 t ≠ 0) := by
  obtain ⟨hreg, hpde, hbc, hnz, hlim⟩ :=
    thm_love_wave_reconstructed_solution hI hW hk hv0 hv hy₀ hker
  rcases (CosseratMaterial.hasPositiveInertia_iff M).mp hI with ⟨_, _, hLc_pos, _⟩
  rcases (CosseratMaterial.hasWaveConditions_iff M).mp hW with ⟨hμe, hμc, _, _⟩
  have hdecay : SatisfiesLoveAsymptoticDecay M (loveWaveU3 M k v y₀)
      (loveWaveTheta1 M k v y₀) (loveWaveTheta2 M k v y₀) := by
    rw [satisfiesLoveAsymptoticDecay_iff]
    intro x₁ t _
    obtain ⟨hu, hth1, hth2, hux1, hux2, hth1x1, _, _, hth2x2⟩ := hlim x₁ t
    refine ⟨hu, hth1, hth2, ?_, ?_, ?_⟩
    · simpa using (hux1.const_mul (M.μ_e + M.μ_c)).sub (hth2.const_mul (2 * M.μ_c))
    · simpa using (hux2.const_mul (M.μ_e + M.μ_c)).add (hth1.const_mul (2 * M.μ_c))
    · simpa using ((hth1x1.const_mul M.α₃).add (hth2x2.const_mul M.α₃)).const_mul
        (M.μ_e * M.L_c ^ 2)
  have h3d_pde : SatisfiesCosseratPDE M (loveDisplacementField (loveWaveU3 M k v y₀))
      (loveMicrorotationField (-loveWaveTheta1 M k v y₀) (-loveWaveTheta2 M k v y₀))
      loveHalfSpace :=
    (satisfiesLovePDE_iff_satisfiesCosseratPDE M
      (fun x₁ x₂ t _ ↦ (hreg x₁ x₂ t).2.2)).mp hpde
  have h3d_bc : SatisfiesTractionFreeBC
      (loveForceStress M (loveWaveU3 M k v y₀)
        (loveWaveTheta1 M k v y₀) (loveWaveTheta2 M k v y₀))
      (loveCoupleStress M (loveWaveTheta1 M k v y₀) (loveWaveTheta2 M k v y₀)) :=
    (satisfiesTractionFreeBC_love_iff_satisfiesLoveBC M (loveWaveU3 M k v y₀)
      (loveWaveTheta1 M k v y₀) (loveWaveTheta2 M k v y₀)).mpr hbc
  exact ⟨hpde, hbc, hdecay, h3d_pde, h3d_bc, hnz⟩

/-- Full 3D Love-wave existence from any subsonic secular root `(loveImpedanceMatrix M k v).det = 0`
(`0 ≤ v < limitingSpeed M k`, `0 < k`). -/
theorem thm_love_wave_3d_from_secular_root {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hW : M.HasWaveConditions) {k v : ℝ} (hk : 0 < k)
    (hv0 : 0 ≤ v) (hv : v < limitingSpeed M k)
    (hdet : (loveImpedanceMatrix M k v).det = 0) :
    ∃ y₀ : Fin 3 → ℂ, y₀ ≠ 0 ∧ loveImpedanceMatrix M k v *ᵥ y₀ = 0 ∧
      SatisfiesLovePDE M (loveWaveU3 M k v y₀)
        (loveWaveTheta1 M k v y₀) (loveWaveTheta2 M k v y₀) ∧
      SatisfiesLoveBC M (loveWaveU3 M k v y₀)
        (loveWaveTheta1 M k v y₀) (loveWaveTheta2 M k v y₀) ∧
      SatisfiesLoveAsymptoticDecay M (loveWaveU3 M k v y₀)
        (loveWaveTheta1 M k v y₀) (loveWaveTheta2 M k v y₀) ∧
      SatisfiesCosseratPDE M (loveDisplacementField (loveWaveU3 M k v y₀))
        (loveMicrorotationField (-loveWaveTheta1 M k v y₀) (-loveWaveTheta2 M k v y₀))
        loveHalfSpace ∧
      SatisfiesTractionFreeBC
        (loveForceStress M (loveWaveU3 M k v y₀)
          (loveWaveTheta1 M k v y₀) (loveWaveTheta2 M k v y₀))
        (loveCoupleStress M (loveWaveTheta1 M k v y₀) (loveWaveTheta2 M k v y₀)) ∧
      (∃ x₁ t : ℝ, loveWaveU3 M k v y₀ x₁ 0 t ≠ 0 ∨
        loveWaveTheta1 M k v y₀ x₁ 0 t ≠ 0 ∨ loveWaveTheta2 M k v y₀ x₁ 0 t ≠ 0) := by
  obtain ⟨y₀, hy₀, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  obtain ⟨hpde, hbc, hdecay, h3d_pde, h3d_bc, hnz⟩ :=
    thm_love_wave_3d_solution hI hW hk hv0 hv hy₀ hker
  exact ⟨y₀, hy₀, hker, hpde, hbc, hdecay, h3d_pde, h3d_bc, hnz⟩

/-! ### 2. Coupled Cosserat Love-Wave Existence & Part 3(d) Counterexample -/

/-- Family of Cosserat materials obtained by varying the Cosserat couple modulus `μ_c` around
`decoupledWitnessMaterial` (`μ_e = 10, «λ_e» = 1, L_c = 1, α₁ = 2, α₂ = 1, α₃ = 1, ρ = 1, j = 1,
τ_c = 1`). -/
@[nolint defsWithUnderscore]
def coupledWitnessMaterial (μ_c : ℝ) : CosseratMaterial :=
  { decoupledWitnessMaterial with μ_c := μ_c }

theorem coupledWitnessMaterial_def (μ_c : ℝ) :
    coupledWitnessMaterial μ_c = { decoupledWitnessMaterial with μ_c := μ_c } := by rfl

@[simp, grind =] theorem coupledWitnessMaterial_μ_c (μ_c : ℝ) :
    (coupledWitnessMaterial μ_c).μ_c = μ_c := by rfl

theorem coupledWitnessMaterial_hasPositiveInertia (μ_c : ℝ) :
    (coupledWitnessMaterial μ_c).HasPositiveInertia := by
  rw [coupledWitnessMaterial_def, CosseratMaterial.hasPositiveInertia_iff]
  norm_num [decoupledWitnessMaterial_def]

theorem coupledWitnessMaterial_hasPositiveEnergy {μ_c : ℝ} (hμc : 0 < μ_c) :
    (coupledWitnessMaterial μ_c).HasPositiveEnergy := by
  rw [coupledWitnessMaterial_def, CosseratMaterial.hasPositiveEnergy_iff]
  norm_num [decoupledWitnessMaterial_def, hμc]

private lemma continuous_loveMatrixX_coupled :
    Continuous (fun μ_c : ℝ ↦ loveMatrixX (coupledWitnessMaterial μ_c) 1) := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · have hfn : (fun μ_c : ℝ ↦ loveMatrixX (coupledWitnessMaterial μ_c) 1 0 0) =
        fun μ_c ↦ 1 ^ 2 * ((10 + μ_c) / 1) := funext fun μ_c ↦ by
      rw [loveMatrixX_apply_00, coupledWitnessMaterial_def, decoupledWitnessMaterial_def]
    exact Continuous.congr (by fun_prop) fun μ_c ↦ (congrFun hfn μ_c).symm
  · simpa [loveMatrixX_apply_of_ne _ _ (by decide : (0 : Fin 3) ≠ 1)] using continuous_const
  · simpa [loveMatrixX_apply_of_ne _ _ (by decide : (0 : Fin 3) ≠ 2)] using continuous_const
  · simpa [loveMatrixX_apply_of_ne _ _ (by decide : (1 : Fin 3) ≠ 0)] using continuous_const
  · simp only [Fin.mk_one, Fin.isValue, loveMatrixX_apply_11, coupledWitnessMaterial_def,
      decoupledWitnessMaterial_def]
    exact continuous_const
  · simpa [loveMatrixX_apply_of_ne _ _ (by decide : (1 : Fin 3) ≠ 2)] using continuous_const
  · simpa [loveMatrixX_apply_of_ne _ _ (by decide : (2 : Fin 3) ≠ 0)] using continuous_const
  · simpa [loveMatrixX_apply_of_ne _ _ (by decide : (2 : Fin 3) ≠ 1)] using continuous_const
  · simp only [Fin.reduceFinMk, loveMatrixX_apply_22, coupledWitnessMaterial_def,
      decoupledWitnessMaterial_def]
    exact continuous_const

private lemma continuous_loveMatrixY_coupled :
    Continuous (fun μ_c : ℝ ↦ loveMatrixY (coupledWitnessMaterial μ_c) 1) := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, loveMatrixY_apply_00]; exact continuous_const
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, loveMatrixY_apply_01]; exact continuous_const
  · simp only [Fin.zero_eta, Fin.reduceFinMk, Fin.isValue, loveMatrixY_apply_02]
    exact continuous_const
  · have hfn : (fun μ_c : ℝ ↦ loveMatrixY (coupledWitnessMaterial μ_c) 1 1 0) =
        fun μ_c ↦ -2 * 1 * μ_c / (1 * 1 * Real.sqrt (1 * 10)) := funext fun μ_c ↦ by
      rw [loveMatrixY_apply_10, coupledWitnessMaterial_def, decoupledWitnessMaterial_def]
    exact Continuous.congr (by fun_prop) fun μ_c ↦ (congrFun hfn μ_c).symm
  · simp only [Fin.mk_one, Fin.isValue, loveMatrixY_apply_11]; exact continuous_const
  · simp only [Fin.mk_one, Fin.isValue, Fin.reduceFinMk, loveMatrixY_apply_12,
      coupledWitnessMaterial_def, decoupledWitnessMaterial_def]
    exact continuous_const
  · simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.isValue, loveMatrixY_apply_20]
    exact continuous_const
  · simp only [Fin.reduceFinMk, Fin.mk_one, Fin.isValue, loveMatrixY_apply_21,
      coupledWitnessMaterial_def, decoupledWitnessMaterial_def]
    exact continuous_const
  · simp only [Fin.reduceFinMk, loveMatrixY_apply_22]; exact continuous_const

private lemma continuous_loveShiftedZ_coupled (v : ℝ) :
    Continuous (fun μ_c : ℝ ↦ loveShiftedZ (coupledWitnessMaterial μ_c) 1 v) := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · have hfn : (fun μ_c : ℝ ↦ loveShiftedZ (coupledWitnessMaterial μ_c) 1 v 0 0) =
        fun μ_c ↦ 1 ^ 2 * (10 + μ_c) / 1 - 1 ^ 2 * v ^ 2 * 1 := funext fun μ_c ↦ by
      rw [loveShiftedZ_apply, loveMatrixZ_apply_00, Matrix.one_apply_eq,
        coupledWitnessMaterial_def, decoupledWitnessMaterial_def]
    exact Continuous.congr (by fun_prop) fun μ_c ↦ (congrFun hfn μ_c).symm
  · simpa [loveShiftedZ_apply] using continuous_const
  · have hfn : (fun μ_c : ℝ ↦ loveShiftedZ (coupledWitnessMaterial μ_c) 1 v 0 2) =
        fun μ_c ↦ 2 * 1 * μ_c / (1 * 1 * Real.sqrt (1 * 10)) - 1 ^ 2 * v ^ 2 * 0 :=
      funext fun μ_c ↦ by
        rw [loveShiftedZ_apply, loveMatrixZ_apply_02, Matrix.one_apply_ne (by decide),
          coupledWitnessMaterial_def, decoupledWitnessMaterial_def]
    exact Continuous.congr (by fun_prop) fun μ_c ↦ (congrFun hfn μ_c).symm
  · simpa [loveShiftedZ_apply] using continuous_const
  · have hfn : (fun μ_c : ℝ ↦ loveShiftedZ (coupledWitnessMaterial μ_c) 1 v 1 1) =
        fun μ_c ↦ (10 * 1 ^ 2 * 1 ^ 2 * (2 * 2 + 1) + 4 * μ_c) /
          (1 * 1 * 10 * 1 ^ 2) - 1 ^ 2 * v ^ 2 * 1 :=
      funext fun μ_c ↦ by
        rw [loveShiftedZ_apply, loveMatrixZ_apply_11, Matrix.one_apply_eq,
          coupledWitnessMaterial_def, decoupledWitnessMaterial_def]
    exact Continuous.congr (by fun_prop) fun μ_c ↦ (congrFun hfn μ_c).symm
  · simpa [loveShiftedZ_apply] using continuous_const
  · have hfn : (fun μ_c : ℝ ↦ loveShiftedZ (coupledWitnessMaterial μ_c) 1 v 2 0) =
        fun μ_c ↦ 2 * 1 * μ_c / (1 * 1 * Real.sqrt (1 * 10)) - 1 ^ 2 * v ^ 2 * 0 :=
      funext fun μ_c ↦ by
        rw [loveShiftedZ_apply, loveMatrixZ_apply_20, Matrix.one_apply_ne (by decide),
          coupledWitnessMaterial_def, decoupledWitnessMaterial_def]
    exact Continuous.congr (by fun_prop) fun μ_c ↦ (congrFun hfn μ_c).symm
  · simpa [loveShiftedZ_apply] using continuous_const
  · have hfn : (fun μ_c : ℝ ↦ loveShiftedZ (coupledWitnessMaterial μ_c) 1 v 2 2) =
        fun μ_c ↦ (10 * 1 ^ 2 * 1 ^ 2 * (2 + 1) + 4 * μ_c) /
          (1 * 1 * 10 * 1 ^ 2) - 1 ^ 2 * v ^ 2 * 1 :=
      funext fun μ_c ↦ by
        rw [loveShiftedZ_apply, loveMatrixZ_apply_22, Matrix.one_apply_eq,
          coupledWitnessMaterial_def, decoupledWitnessMaterial_def]
    exact Continuous.congr (by fun_prop) fun μ_c ↦ (congrFun hfn μ_c).symm

/-- There exists a strictly positive-energy coupled Cosserat material `M` (`0 < μ_c`,
`HasPositiveInertia`, `HasPositiveEnergy`, `HasWaveConditions`) at wavenumber `k = 1` that admits a
**unique** subsonic Love wave speed `v_* ∈ (0, limitingSpeed M 1)` (with full 3D solution), while
`loveImpedanceMatrix M 1 v₁` fails to be positive definite at
`v₁ = 173 / 100 ∈ (v_*, limitingSpeed M 1)`. -/
theorem exists_coupled_cosserat_unique_love_wave_and_not_posDef :
    ∃ M : CosseratMaterial,
      M.HasPositiveInertia ∧
      M.HasPositiveEnergy ∧
      M.HasWaveConditions ∧
      (∃! v : ℝ, v ∈ Set.Ioo 0 (limitingSpeed M 1) ∧
        (loveImpedanceMatrix M 1 v).det = 0) ∧
      (∃ v₁ : ℝ, v₁ ∈ Set.Ioo 0 (limitingSpeed M 1) ∧
        ¬ (loveImpedanceMatrix M 1 v₁).PosDef) := by
  let v₁ : ℝ := 173 / 100
  have hv₁_pos : 0 < v₁ := by norm_num [v₁]
  have hdec := re_det_surfaceImpedance_decoupledWitnessMaterial_neg
  have hv₁_lt0 : v₁ < decoupledLimitingSpeed decoupledWitnessMaterial := hdec.1
  have hdet0_neg : ((Matrix.surfaceImpedance (loveMatrixX (coupledWitnessMaterial 0) 1)
      (loveMatrixY (coupledWitnessMaterial 0) 1)
      (loveShiftedZ (coupledWitnessMaterial 0) 1 v₁)).det).re < 0 := by
    have h0 : coupledWitnessMaterial 0 = decoupledWitnessMaterial := by
      ext <;> simp [coupledWitnessMaterial_def, decoupledWitnessMaterial_def]
    simpa [h0, v₁] using hdec.2
  have hrot0 : Matrix.IsRotationalPosDef (loveMatrixX (coupledWitnessMaterial 0) 1)
      (loveMatrixY (coupledWitnessMaterial 0) 1)
      (loveShiftedZ (coupledWitnessMaterial 0) 1 v₁) := by
    have h0 : coupledWitnessMaterial 0 = decoupledWitnessMaterial := by
      ext <;> simp [coupledWitnessMaterial_def, decoupledWitnessMaterial_def]
    rw [h0]
    exact isRotationalPosDef_love_of_lt_decoupledLimitingSpeed
      decoupledWitnessMaterial_hasPositiveInertia
      decoupledWitnessMaterial_hasDecoupledWaveConditions
      decoupledWitnessMaterial_μ_c one_ne_zero hv₁_pos.le hv₁_lt0
  have hrot_ev : ∀ᶠ μ_c : ℝ in 𝓝 0,
      Matrix.IsRotationalPosDef (loveMatrixX (coupledWitnessMaterial μ_c) 1)
        (loveMatrixY (coupledWitnessMaterial μ_c) 1)
        (loveShiftedZ (coupledWitnessMaterial μ_c) 1 v₁) :=
    hrot0.eventually_nhds continuous_loveMatrixX_coupled.continuousAt
      continuous_loveMatrixY_coupled.continuousAt (continuous_loveShiftedZ_coupled v₁).continuousAt
      (Filter.Eventually.of_forall fun μ_c ↦ isSymm_loveMatrixX _ _)
      (Filter.Eventually.of_forall fun μ_c ↦ isSymm_loveShiftedZ _ _ _)
  have hcont_re : ContinuousAt (fun μ_c : ℝ ↦
      ((Matrix.surfaceImpedance (loveMatrixX (coupledWitnessMaterial μ_c) 1)
        (loveMatrixY (coupledWitnessMaterial μ_c) 1)
        (loveShiftedZ (coupledWitnessMaterial μ_c) 1 v₁)).det).re) 0 := by
    have hM := Matrix.continuousAt_surfaceImpedance hrot0
      continuous_loveMatrixX_coupled.continuousAt
      continuous_loveMatrixY_coupled.continuousAt
      (continuous_loveShiftedZ_coupled v₁).continuousAt
    exact Complex.continuous_re.continuousAt.comp
      ((continuous_id.matrix_det).continuousAt.comp hM)
  have hneg_ev : ∀ᶠ μ_c : ℝ in 𝓝 0,
      ((Matrix.surfaceImpedance (loveMatrixX (coupledWitnessMaterial μ_c) 1)
        (loveMatrixY (coupledWitnessMaterial μ_c) 1)
        (loveShiftedZ (coupledWitnessMaterial μ_c) 1 v₁)).det).re < 0 :=
    hcont_re.eventually (Iio_mem_nhds hdet0_neg)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp (hrot_ev.and hneg_ev)
  let μ_c₀ : ℝ := δ / 2
  have hμc₀_pos : 0 < μ_c₀ := half_pos hδ_pos
  have hμc₀_dist : dist μ_c₀ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hμc₀_pos]
    exact half_lt_self hδ_pos
  obtain ⟨hrot_c, hdet_c_neg⟩ := hδ_ball hμc₀_dist
  let M : CosseratMaterial := coupledWitnessMaterial μ_c₀
  have hI : M.HasPositiveInertia := coupledWitnessMaterial_hasPositiveInertia μ_c₀
  have hE : M.HasPositiveEnergy := coupledWitnessMaterial_hasPositiveEnergy hμc₀_pos
  have hP : M.HasPlanarStaticPositivity := hE.hasPlanarStaticPositivity
  have hW : M.HasWaveConditions := hE.hasWaveConditions
  have hlim_spec := (prop_limitingSpeed_exists_and_real_root_ge hI hW one_ne_zero).1
  have hv₁_lt_lim : v₁ < limitingSpeed M 1 := by
    rw [isLimitingSpeed_iff] at hlim_spec
    refine (hlim_spec.2 v₁ hv₁_pos.le).mp fun r hr0 ↦ ?_
    have hpen := hrot_c.det_complex_pencil_add_ne_zero r
    have hchar_eq : loveCharMatrix M 1 v₁ (r : ℂ) =
        (r : ℂ) ^ 2 • (loveMatrixX M 1).map (algebraMap ℝ ℂ) +
        (r : ℂ) • (loveMatrixY M 1 + (loveMatrixY M 1)ᵀ).map (algebraMap ℝ ℂ) +
        (loveShiftedZ M 1 v₁).map (algebraMap ℝ ℂ) := by
      rw [loveCharMatrix_def, loveShiftedZ_def]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
        Complex.coe_algebraMap, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_pow, Complex.ofReal_one, Matrix.one_apply]
      split_ifs <;> simp; ring
    exact hpen (hchar_eq ▸ hr0)
  have hsec := thm_love_secular_unique_and_iff hI hW zero_lt_one
  have hv₁_ico : v₁ ∈ Set.Ico 0 (limitingSpeed M 1) := ⟨hv₁_pos.le, hv₁_lt_lim⟩
  have hdet_M_neg : ((loveImpedanceMatrix M 1 v₁).det).re < 0 := by
    rw [loveImpedanceMatrix_def]; exact hdet_c_neg
  have hex_uniq : ∃! v : ℝ, v ∈ Set.Ioo 0 (limitingSpeed M 1) ∧
      (loveImpedanceMatrix M 1 v).det = 0 :=
    (hsec.2.2.1 hP).mpr ⟨v₁, hv₁_ico, hdet_M_neg.le⟩
  have hnot_pd : ¬ (loveImpedanceMatrix M 1 v₁).PosDef := by
    intro hpd
    have hpos : 0 < ((loveImpedanceMatrix M 1 v₁).det).re := by
      rw [loveImpedanceMatrix_def] at hpd ⊢
      exact hrot_c.posDef_surfaceImpedance_iff_re_det_pos_fin3.mp hpd
    exact lt_irrefl 0 (hpos.trans hdet_M_neg)
  exact ⟨M, hI, hE, hW, hex_uniq, ⟨v₁, ⟨hv₁_pos, hv₁_lt_lim⟩, hnot_pd⟩⟩

/-- Even at `v = 0`, Eq. (2.11) (`HasWaveConditions`) and `HasPositiveInertia` alone do not
guarantee positive definiteness of `loveImpedanceMatrix M 1 0`: perturbing
`M₀ := { unitCosseratMaterial with μ_c := 0, α₁ := -5, α₂ := 6, α₃ := 11 }` by a small
`μ_c > 0` yields a coupled material satisfying `HasPositiveInertia` and `HasWaveConditions`
for which `loveImpedanceMatrix M 1 0` has negative real determinant and fails to be positive
definite. -/
theorem exists_waveOnly_impedance_zero_not_posDef :
    ∃ M : CosseratMaterial,
      M.HasPositiveInertia ∧
      M.HasWaveConditions ∧
      ¬ M.HasPlanarStaticPositivity ∧
      0 < limitingSpeed M 1 ∧
      ¬ (loveImpedanceMatrix M 1 0).PosDef := by
  let M₀ : CosseratMaterial := ⟨1, 1, 0, 1, -5, 6, 11, 1, 1, 1⟩
  let Mw : ℝ → CosseratMaterial := fun μ_c ↦ ⟨1, 1, μ_c, 1, -5, 6, 11, 1, 1, 1⟩
  have hI₀ : M₀.HasPositiveInertia := by
    norm_num [M₀, CosseratMaterial.hasPositiveInertia_iff]
  have hDW₀ : M₀.HasDecoupledWaveConditions := by
    norm_num [M₀, CosseratMaterial.hasDecoupledWaveConditions_iff]
  have hvHat₀ : 0 < decoupledLimitingSpeed M₀ := decoupledLimitingSpeed_pos hI₀ hDW₀
  have hMw0 : Mw 0 = M₀ := rfl
  have hrot₀ : Matrix.IsRotationalPosDef (loveMatrixX (Mw 0) 1) (loveMatrixY (Mw 0) 1)
      (loveShiftedZ (Mw 0) 1 0) := by
    rw [hMw0]
    exact isRotationalPosDef_love_of_lt_decoupledLimitingSpeed hI₀ hDW₀ rfl
      one_ne_zero le_rfl hvHat₀
  have hrot_micro : Matrix.IsRotationalPosDef (decoupledMicroT M₀ 1) (decoupledMicroR M₀ 1)
      (decoupledMicroQ M₀ 1 0) := by
    refine isRotationalPosDef_decoupledMicro hI₀ (by norm_num [M₀]) (by norm_num [M₀])
      one_ne_zero le_rfl ?_
    have hc := decoupledMicroSpeedC_pos hI₀
    have hmin : min (decoupledMicroSpeedC M₀ * Real.sqrt (M₀.α₁ + M₀.α₂))
        (decoupledMicroSpeedC M₀ * Real.sqrt (2 * M₀.α₁ + M₀.α₃)) =
        decoupledMicroSpeedC M₀ := by
      dsimp [M₀]; norm_num
    rwa [hmin]
  have hE_micro : (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.surfaceDecayGenerator (decoupledMicroT M₀ 1) (decoupledMicroR M₀ 1)
        (decoupledMicroQ M₀ 1 0) := by
    refine hrot_micro.eq_surfaceDecayGenerator_of_quadratic_eq (fun μ hμ ↦ ?_) ?_
    · have hμ_eq : μ = 1 := by
        by_contra hne
        rw [spectrum.mem_iff] at hμ
        apply hμ
        rw [Algebra.algebraMap_eq_smul_one,
          show μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - 1 = (μ - 1) • 1 by rw [sub_smul, one_smul]]
        exact ⟨⟨(μ - 1) • 1, (μ - 1)⁻¹ • 1,
          by rw [smul_mul_smul_comm, mul_inv_cancel₀ (sub_ne_zero.mpr hne), one_smul, one_mul],
          by rw [smul_mul_smul_comm, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul, one_mul]⟩,
          rfl⟩
      rw [hμ_eq, Complex.one_re]; exact zero_lt_one
    · have hR_skew : decoupledMicroR M₀ 1 + (decoupledMicroR M₀ 1)ᵀ = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [M₀, decoupledMicroR_def] <;> norm_num
      rw [hR_skew, Matrix.map_zero _ (map_zero _), smul_zero, zero_mul, sub_zero, one_pow,
        mul_one, sub_eq_zero]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M₀, decoupledMicroT_def, decoupledMicroQ_def] <;> norm_num
  have hN_eq : decoupledMicroImpedanceN M₀ 1 0 =
      Matrix.of ![![(1 : ℂ), (11 : ℂ) * Complex.I], ![-(11 : ℂ) * Complex.I, (1 : ℂ)]] := by
    rw [decoupledMicroImpedanceN_def,
      Matrix.surfaceImpedance_eq_mul_surfaceDecayGenerator hrot_micro.posDef_left, ← hE_micro]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M₀, decoupledMicroT_def, decoupledMicroR_def] <;> ring
  have hdet0_neg : ((Matrix.surfaceImpedance (loveMatrixX (Mw 0) 1) (loveMatrixY (Mw 0) 1)
      (loveShiftedZ (Mw 0) 1 0)).det).re < 0 := by
    rw [hMw0]
    have hμe : (0 : ℝ) < M₀.μ_e := by norm_num [M₀]
    have hρ : (0 : ℝ) < M₀.ρ := by norm_num [M₀]
    have hcT : 0 < classicShearSpeed M₀ := classicShearSpeed_pos hμe hρ
    rw [surfaceImpedance_love_eq_blockDiag12_of_μ_c_eq_zero hI₀ hDW₀ rfl one_ne_zero le_rfl hvHat₀,
      blockDiag12_det, surfaceImpedance_decoupledMacro_eq hμe hρ one_ne_zero le_rfl hcT, hN_eq,
      Matrix.det_fin_one, Matrix.det_fin_two]
    have hsq : M₀.μ_e * (M₀.μ_e - M₀.ρ * 0 ^ 2) = 1 := by norm_num [M₀]
    rw [hsq, Real.sqrt_one]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, M₀,
      Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    norm_num
  have hcontX : Continuous (fun μ_c : ℝ ↦ loveMatrixX (Mw μ_c) 1) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · have hfn : (fun μ_c : ℝ ↦ loveMatrixX (Mw μ_c) 1 0 0) = fun μ_c ↦ 1 ^ 2 * ((1 + μ_c) / 1) :=
        funext fun μ_c ↦ by rw [loveMatrixX_apply_00]
      exact Continuous.congr (by fun_prop) fun μ_c ↦ (congrFun hfn μ_c).symm
    · simpa [loveMatrixX_apply_of_ne _ _ (by decide : (0 : Fin 3) ≠ 1)] using continuous_const
    · simpa [loveMatrixX_apply_of_ne _ _ (by decide : (0 : Fin 3) ≠ 2)] using continuous_const
    · simpa [loveMatrixX_apply_of_ne _ _ (by decide : (1 : Fin 3) ≠ 0)] using continuous_const
    · simp only [Fin.mk_one, Fin.isValue, loveMatrixX_apply_11, Mw]; exact continuous_const
    · simpa [loveMatrixX_apply_of_ne _ _ (by decide : (1 : Fin 3) ≠ 2)] using continuous_const
    · simpa [loveMatrixX_apply_of_ne _ _ (by decide : (2 : Fin 3) ≠ 0)] using continuous_const
    · simpa [loveMatrixX_apply_of_ne _ _ (by decide : (2 : Fin 3) ≠ 1)] using continuous_const
    · simp only [Fin.reduceFinMk, loveMatrixX_apply_22, Mw]; exact continuous_const
  have hcontY : Continuous (fun μ_c : ℝ ↦ loveMatrixY (Mw μ_c) 1) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, loveMatrixY_apply_00]; exact continuous_const
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, loveMatrixY_apply_01]
      exact continuous_const
    · simp only [Fin.zero_eta, Fin.reduceFinMk, Fin.isValue, loveMatrixY_apply_02]
      exact continuous_const
    · have hfn : (fun μ_c : ℝ ↦ loveMatrixY (Mw μ_c) 1 1 0) =
          fun μ_c ↦ -2 * 1 * μ_c / (1 * 1 * Real.sqrt (1 * 1)) := funext fun μ_c ↦ by
        rw [loveMatrixY_apply_10]
      exact Continuous.congr (by fun_prop) fun μ_c ↦ (congrFun hfn μ_c).symm
    · simp only [Fin.mk_one, Fin.isValue, loveMatrixY_apply_11]; exact continuous_const
    · simp only [Fin.mk_one, Fin.isValue, Fin.reduceFinMk, loveMatrixY_apply_12, Mw]
      exact continuous_const
    · simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.isValue, loveMatrixY_apply_20]
      exact continuous_const
    · simp only [Fin.reduceFinMk, Fin.mk_one, Fin.isValue, loveMatrixY_apply_21, Mw]
      exact continuous_const
    · simp only [Fin.reduceFinMk, loveMatrixY_apply_22]; exact continuous_const
  have hcontZ : Continuous (fun μ_c : ℝ ↦ loveShiftedZ (Mw μ_c) 1 0) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · have hfn : (fun μ_c : ℝ ↦ loveShiftedZ (Mw μ_c) 1 0 0 0) =
          fun μ_c ↦ 1 ^ 2 * (1 + μ_c) / 1 - 1 ^ 2 * 0 ^ 2 * 1 := funext fun μ_c ↦ by
        rw [loveShiftedZ_apply, loveMatrixZ_apply_00, Matrix.one_apply_eq]
      exact Continuous.congr (by fun_prop) fun μ_c ↦ (congrFun hfn μ_c).symm
    · simpa [loveShiftedZ_apply] using continuous_const
    · have hfn : (fun μ_c : ℝ ↦ loveShiftedZ (Mw μ_c) 1 0 0 2) =
          fun μ_c ↦ 2 * 1 * μ_c / (1 * 1 * Real.sqrt (1 * 1)) - 1 ^ 2 * 0 ^ 2 * 0 :=
        funext fun μ_c ↦ by
          rw [loveShiftedZ_apply, loveMatrixZ_apply_02, Matrix.one_apply_ne (by decide)]
      exact Continuous.congr (by fun_prop) fun μ_c ↦ (congrFun hfn μ_c).symm
    · simpa [loveShiftedZ_apply] using continuous_const
    · have hfn : (fun μ_c : ℝ ↦ loveShiftedZ (Mw μ_c) 1 0 1 1) =
          fun μ_c ↦ (1 * 1 ^ 2 * 1 ^ 2 * (2 * (-5) + 11) + 4 * μ_c) /
            (1 * 1 * 1 * 1 ^ 2) - 1 ^ 2 * 0 ^ 2 * 1 :=
        funext fun μ_c ↦ by rw [loveShiftedZ_apply, loveMatrixZ_apply_11, Matrix.one_apply_eq]
      exact Continuous.congr (by fun_prop) fun μ_c ↦ (congrFun hfn μ_c).symm
    · simpa [loveShiftedZ_apply] using continuous_const
    · have hfn : (fun μ_c : ℝ ↦ loveShiftedZ (Mw μ_c) 1 0 2 0) =
          fun μ_c ↦ 2 * 1 * μ_c / (1 * 1 * Real.sqrt (1 * 1)) - 1 ^ 2 * 0 ^ 2 * 0 :=
        funext fun μ_c ↦ by
          rw [loveShiftedZ_apply, loveMatrixZ_apply_20, Matrix.one_apply_ne (by decide)]
      exact Continuous.congr (by fun_prop) fun μ_c ↦ (congrFun hfn μ_c).symm
    · simpa [loveShiftedZ_apply] using continuous_const
    · have hfn : (fun μ_c : ℝ ↦ loveShiftedZ (Mw μ_c) 1 0 2 2) =
          fun μ_c ↦ (1 * 1 ^ 2 * 1 ^ 2 * (-5 + 6) + 4 * μ_c) /
            (1 * 1 * 1 * 1 ^ 2) - 1 ^ 2 * 0 ^ 2 * 1 :=
        funext fun μ_c ↦ by rw [loveShiftedZ_apply, loveMatrixZ_apply_22, Matrix.one_apply_eq]
      exact Continuous.congr (by fun_prop) fun μ_c ↦ (congrFun hfn μ_c).symm
  have hrot_ev : ∀ᶠ μ_c : ℝ in 𝓝 0,
      Matrix.IsRotationalPosDef (loveMatrixX (Mw μ_c) 1) (loveMatrixY (Mw μ_c) 1)
        (loveShiftedZ (Mw μ_c) 1 0) :=
    hrot₀.eventually_nhds hcontX.continuousAt hcontY.continuousAt hcontZ.continuousAt
      (Filter.Eventually.of_forall fun μ_c ↦ isSymm_loveMatrixX _ _)
      (Filter.Eventually.of_forall fun μ_c ↦ isSymm_loveShiftedZ _ _ _)
  have hcont_re : ContinuousAt (fun μ_c : ℝ ↦
      ((Matrix.surfaceImpedance (loveMatrixX (Mw μ_c) 1) (loveMatrixY (Mw μ_c) 1)
        (loveShiftedZ (Mw μ_c) 1 0)).det).re) 0 := by
    have hM := Matrix.continuousAt_surfaceImpedance hrot₀
      hcontX.continuousAt hcontY.continuousAt hcontZ.continuousAt
    exact Complex.continuous_re.continuousAt.comp
      ((continuous_id.matrix_det).continuousAt.comp hM)
  have hneg_ev : ∀ᶠ μ_c : ℝ in 𝓝 0,
      ((Matrix.surfaceImpedance (loveMatrixX (Mw μ_c) 1) (loveMatrixY (Mw μ_c) 1)
        (loveShiftedZ (Mw μ_c) 1 0)).det).re < 0 :=
    hcont_re.eventually (Iio_mem_nhds hdet0_neg)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp (hrot_ev.and hneg_ev)
  let μ_c₀ : ℝ := δ / 2
  have hμc₀_pos : 0 < μ_c₀ := half_pos hδ_pos
  have hμc₀_dist : dist μ_c₀ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hμc₀_pos]; exact half_lt_self hδ_pos
  obtain ⟨hrot_c, hdet_c_neg⟩ := hδ_ball hμc₀_dist
  let M : CosseratMaterial := Mw μ_c₀
  have hI : M.HasPositiveInertia := by
    norm_num [M, Mw, CosseratMaterial.hasPositiveInertia_iff]
  have hW : M.HasWaveConditions := by
    norm_num [M, Mw, CosseratMaterial.hasWaveConditions_iff, hμc₀_pos]
  have hnotP : ¬ M.HasPlanarStaticPositivity := by
    norm_num [M, Mw, CosseratMaterial.hasPlanarStaticPositivity_iff]
  have hvHat_pos : 0 < limitingSpeed M 1 := by
    have hlim := (prop_limitingSpeed_exists_and_real_root_ge hI hW one_ne_zero).1
    rw [isLimitingSpeed_iff] at hlim
    exact hlim.1
  have hnot_pd : ¬ (loveImpedanceMatrix M 1 0).PosDef := by
    intro hpd
    have hpos : 0 < ((loveImpedanceMatrix M 1 0).det).re := by
      rw [loveImpedanceMatrix_def] at hpd ⊢
      exact hrot_c.posDef_surfaceImpedance_iff_re_det_pos_fin3.mp hpd
    have hdet_M_neg : ((loveImpedanceMatrix M 1 0).det).re < 0 := by
      rw [loveImpedanceMatrix_def]; exact hdet_c_neg
    exact lt_irrefl 0 (hpos.trans hdet_M_neg)
  exact ⟨M, hI, hW, hnotP, hvHat_pos, hnot_pd⟩

/-! ### 3. Decoupled `μ_c = 0` Macro-Displacement Vanishing (`lines 1104, 1160, 1210`) -/

/-- **Vanishing of macroscopic Love displacement `u₃` in the decoupled limit (`μ_c = 0`)
(`lines 1104, 1160, 1210`)**: whenever `M.HasPositiveInertia`, `M.HasDecoupledWaveConditions`,
`M.μ_c = 0`, `0 < k`, and `0 ≤ v < decoupledLimitingSpeed M`, any kernel vector `y₀` of
`loveImpedanceMatrix M k v` satisfies `y₀ 0 = 0`, and the reconstructed macroscopic
displacement `loveWaveU3 M k v y₀` vanishes identically on `ℝ³` (`u₃(x₁, x₂, t) = 0`), even
when `y₀ ≠ 0` produces a nontrivial microrotational surface wave `(ϑ₁, ϑ₂)`. -/
theorem thm_decoupled_love_wave_u3_eq_zero {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hDW : M.HasDecoupledWaveConditions) (hμc : M.μ_c = 0)
    {k v : ℝ} (hk : 0 < k) (hv0 : 0 ≤ v) (hv : v < decoupledLimitingSpeed M)
    {y₀ : Fin 3 → ℂ} (hker : loveImpedanceMatrix M k v *ᵥ y₀ = 0) :
    y₀ 0 = 0 ∧ ∀ x₁ x₂ t : ℝ, loveWaveU3 M k v y₀ x₁ x₂ t = 0 := by
  have hker' : Matrix.surfaceImpedance (loveMatrixX M k) (loveMatrixY M k)
      (loveShiftedZ M k v) *ᵥ y₀ = 0 := by
    rwa [← loveImpedanceMatrix_def]
  have hy₀0 : y₀ 0 = 0 :=
    surfaceImpedance_love_mulVec_eq_zero_apply_zero_of_μ_c_eq_zero hI hDW hμc hk.ne' hv0 hv hker'
  refine ⟨hy₀0, fun x₁ x₂ t ↦ ?_⟩
  have hE : loveDecayGenerator M k v =
      blockDiag12
        (Matrix.surfaceDecayGenerator (decoupledMacroT M k) 0 (decoupledMacroQ M k v))
        (Matrix.surfaceDecayGenerator (decoupledMicroT M k) (decoupledMicroR M k)
          (decoupledMicroQ M k v)) := by
    rw [loveDecayGenerator_def]
    exact surfaceDecayGenerator_love_eq_blockDiag12_of_μ_c_eq_zero hI hDW hμc hk.ne' hv0 hv
  set E := loveDecayGenerator M k v
  set a : ℂ := (k : ℂ) * E 0 0
  let g : ℝ → ℂ := fun s ↦ Complex.exp (a * (s : ℂ)) * loveDepthProfileY M k v y₀ s 0
  have hdg : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hdY := Matrix.hasDerivAt_exp_neg_mul_smul_mulVec E k y₀ s
    have hfun : (fun τ : ℝ ↦ loveDepthProfileY M k v y₀ τ 0) =
        ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 0) ∘
          (fun τ : ℝ ↦ NormedSpace.exp ((-k * τ) • E) *ᵥ y₀) :=
      funext fun τ ↦ by rw [loveDepthProfileY_def]; rfl
    have hdY0 : HasDerivAt (fun τ : ℝ ↦ loveDepthProfileY M k v y₀ τ 0)
        (((-k) • (E *ᵥ loveDepthProfileY M k v y₀ s)) 0) s := by
      rw [hfun, loveDepthProfileY_def]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 0).hasFDerivAt
        |>.comp_hasDerivAt s hdY
    have hE01 : E 0 1 = 0 := by rw [hE, blockDiag12_apply_01]
    have hE02 : E 0 2 = 0 := by rw [hE, blockDiag12_apply_02]
    have hval : ((-k) • (E *ᵥ loveDepthProfileY M k v y₀ s)) 0 =
        -(a * loveDepthProfileY M k v y₀ s 0) := by
      simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
        hE01, hE02, zero_mul, add_zero, Complex.real_smul, Complex.ofReal_neg, a]
      ring
    rw [hval] at hdY0
    have hexp : HasDerivAt (fun τ : ℝ ↦ Complex.exp (a * (τ : ℂ)))
        (Complex.exp (a * (s : ℂ)) * (a * 1)) s :=
      ((hasDerivAt_id' s).ofReal_comp.const_mul a).cexp
    have hmul := hexp.mul hdY0
    convert hmul using 1
    ring
  have hg_const : g x₂ = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hdg s).differentiableAt) (fun s ↦ (hdg s).deriv) x₂ 0
  have hg0 : g 0 = 0 := by
    simp [g, hy₀0]
  rw [hg0] at hg_const
  have hY0 : loveDepthProfileY M k v y₀ x₂ 0 = 0 :=
    (mul_eq_zero.mp hg_const).resolve_left (Complex.exp_ne_zero _)
  have hZ0 : loveDepthProfileZ M k v y₀ x₂ 0 = 0 := by
    rw [loveDepthProfileZ_def]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, hY0, mul_zero,
      zero_add, Matrix.map_apply, Complex.coe_algebraMap,
      inertiaInvSqrtMatrix_apply_of_ne M (by decide : (0 : Fin 3) ≠ 1),
      inertiaInvSqrtMatrix_apply_of_ne M (by decide : (0 : Fin 3) ≠ 2),
      Complex.ofReal_zero, zero_mul]
  simp [loveWaveU3_apply, hZ0]

private lemma exists_x1_re_exp_unit_ne_zero {w : ℂ} (hw : w ≠ 0) (v : ℝ) :
    ∃ x₁ : ℝ, (w * Complex.exp (Complex.I * (1 : ℝ) * ((x₁ : ℂ) - (v : ℂ) * (0 : ℝ)))).re ≠
      0 := by
  by_cases hre : w.re ≠ 0
  · exact ⟨0, by simpa using hre⟩
  · push Not at hre
    have him : w.im ≠ 0 := fun him0 ↦ hw (Complex.ext hre him0)
    refine ⟨Real.pi / 2, ?_⟩
    have harg : Complex.I * (1 : ℝ) * (((Real.pi / 2 : ℝ) : ℂ) - (v : ℂ) * (0 : ℝ)) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simpa [Complex.mul_I_re] using neg_ne_zero.mpr him

/-- **Decoupled `μ_c = 0` existence witness (`lines 1104, 1160, 1210`)**: on
`M₀ = decoupledWitnessMaterial` (`μ_c = 0`, satisfying `HasPositiveInertia` and
`HasDecoupledWaveConditions`) at `k = 1`, there exists a **unique** subsonic secular root
`v_* ∈ (0, decoupledLimitingSpeed M₀)` solving `(loveImpedanceMatrix M₀ 1 v_*).det = 0`, and
every nonzero kernel amplitude `y₀ ∈ ker(loveImpedanceMatrix M₀ 1 v_*)` produces a nontrivial
surface microrotational wave `(ϑ₁, ϑ₂)` whose macroscopic displacement `u₃` vanishes identically
everywhere (`∀ x₁ x₂ t, loveWaveU3 M₀ 1 v_* y₀ x₁ x₂ t = 0`). -/
theorem exists_decoupled_cosserat_unique_love_wave_with_u3_eq_zero :
    let M₀ := decoupledWitnessMaterial
    M₀.HasPositiveInertia ∧
    M₀.HasDecoupledWaveConditions ∧
    M₀.μ_c = 0 ∧
    (∃! v : ℝ, v ∈ Set.Ioo 0 (decoupledLimitingSpeed M₀) ∧
      (loveImpedanceMatrix M₀ 1 v).det = 0) ∧
    (∀ v : ℝ, v ∈ Set.Ioo 0 (decoupledLimitingSpeed M₀) →
      (loveImpedanceMatrix M₀ 1 v).det = 0 →
      ∃ y₀ : Fin 3 → ℂ, y₀ ≠ 0 ∧ loveImpedanceMatrix M₀ 1 v *ᵥ y₀ = 0 ∧
        (∀ x₁ x₂ t : ℝ, loveWaveU3 M₀ 1 v y₀ x₁ x₂ t = 0) ∧
        (∃ x₁ t : ℝ, loveWaveTheta1 M₀ 1 v y₀ x₁ 0 t ≠ 0 ∨
          loveWaveTheta2 M₀ 1 v y₀ x₁ 0 t ≠ 0)) := by
  dsimp only
  set M₀ := decoupledWitnessMaterial
  have hI : M₀.HasPositiveInertia := decoupledWitnessMaterial_hasPositiveInertia
  have hDW : M₀.HasDecoupledWaveConditions := decoupledWitnessMaterial_hasDecoupledWaveConditions
  have hμc : M₀.μ_c = 0 := decoupledWitnessMaterial_μ_c
  have hvHat : 0 < decoupledLimitingSpeed M₀ :=
    (by norm_num : (0 : ℝ) < 173 / 100).trans re_det_surfaceImpedance_decoupledWitnessMaterial_neg.1
  have hX_inv : (loveMatrixX M₀ 1)⁻¹ = Matrix.diagonal ![1 / 10, 1 / 3, 1 / 5] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [loveMatrixX_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i <;> norm_num [M₀, decoupledWitnessMaterial_def]
  have hrot0 := isRotationalPosDef_love_of_lt_decoupledLimitingSpeed hI hDW hμc one_ne_zero
    le_rfl hvHat
  let S₀ := loveShiftedZ M₀ 1 0 -
    loveMatrixY M₀ 1 * (loveMatrixX M₀ 1)⁻¹ * (loveMatrixY M₀ 1)ᵀ
  have hS₀_symm : S₀.IsSymm := by
    dsimp only [S₀]
    rw [Matrix.IsSymm, Matrix.transpose_sub, (isSymm_loveShiftedZ _ _ _).eq,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv, (isSymm_loveMatrixX _ _).eq, Matrix.mul_assoc]
  have hS₀_pd : S₀.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hS₀_symm) fun w hw ↦ ?_
    rw [star_trivial]
    have hquad : w ⬝ᵥ S₀ *ᵥ w =
        10 * w 0 ^ 2 + (24 / 5) * w 1 ^ 2 + (8 / 3) * w 2 ^ 2 := by
      dsimp only [S₀]; rw [hX_inv]
      simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_three, Fin.isValue,
        loveShiftedZ_apply, loveMatrixZ_apply_00, loveMatrixZ_apply_01, loveMatrixZ_apply_02,
        loveMatrixZ_apply_10, loveMatrixZ_apply_11, loveMatrixZ_apply_12,
        loveMatrixZ_apply_20, loveMatrixZ_apply_21, loveMatrixZ_apply_22,
        loveMatrixY_apply_00, loveMatrixY_apply_01, loveMatrixY_apply_02,
        loveMatrixY_apply_10, loveMatrixY_apply_11, loveMatrixY_apply_12,
        loveMatrixY_apply_20, loveMatrixY_apply_21, loveMatrixY_apply_22,
        Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte, M₀, decoupledWitnessMaterial_def]
      ring
    rw [hquad]
    have h0_nn : 0 ≤ 10 * w 0 ^ 2 := by positivity
    have h1_nn : 0 ≤ (24 / 5) * w 1 ^ 2 := by positivity
    have h2_nn : 0 ≤ (8 / 3) * w 2 ^ 2 := by positivity
    by_cases hw0 : w 0 ≠ 0
    · linarith [mul_pos (by norm_num : (0 : ℝ) < 10) (sq_pos_of_ne_zero hw0)]
    · push Not at hw0
      by_cases hw1 : w 1 ≠ 0
      · linarith [mul_pos (by norm_num : (0 : ℝ) < 24 / 5) (sq_pos_of_ne_zero hw1)]
      · push Not at hw1
        have hw2 : w 2 ≠ 0 := fun h2 ↦ hw (by ext i; fin_cases i <;> simp [hw0, hw1, h2])
        linarith [mul_pos (by norm_num : (0 : ℝ) < 8 / 3) (sq_pos_of_ne_zero hw2)]
  have hd0_pos : 0 < ((loveImpedanceMatrix M₀ 1 0).det).re := by
    rw [loveImpedanceMatrix_def]
    exact hrot0.posDef_surfaceImpedance_iff_re_det_pos_fin3.mp
      (hrot0.posDef_surfaceImpedance_of_posDef_schur hS₀_pd)
  have hd0_ne : (loveImpedanceMatrix M₀ 1 0).det ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hd0_pos; exact lt_irrefl 0 hd0_pos
  have hdec := re_det_surfaceImpedance_decoupledWitnessMaterial_neg
  have hsec := thm_decoupled_secular_unique_and_iff hI hDW hμc zero_lt_one
  have hv₁_ico : (173 / 100 : ℝ) ∈ Set.Ico 0 (decoupledLimitingSpeed M₀) :=
    ⟨by norm_num, hdec.1⟩
  have hd1_le : ((Matrix.surfaceImpedance (loveMatrixX M₀ 1) (loveMatrixY M₀ 1)
      (loveShiftedZ M₀ 1 (173 / 100))).det).re ≤ 0 := hdec.2.le
  obtain ⟨vStar, ⟨hvStar_ico, hdetStar⟩, hvStar_uniq⟩ :=
    hsec.2.1.mpr ⟨by simpa [loveImpedanceMatrix_def] using hd0_pos.le,
      ⟨173 / 100, hv₁_ico, hd1_le⟩⟩
  have hvStar_pos : 0 < vStar := lt_of_le_of_ne hvStar_ico.1 fun h0 ↦
    hd0_ne (by simpa [loveImpedanceMatrix_def, h0] using hdetStar)
  have hex_uniq : ∃! v : ℝ, v ∈ Set.Ioo 0 (decoupledLimitingSpeed M₀) ∧
      (loveImpedanceMatrix M₀ 1 v).det = 0 := by
    refine ⟨vStar, ⟨⟨hvStar_pos, hvStar_ico.2⟩, ?_⟩, fun u ⟨hu_ioo, hu_det⟩ ↦ ?_⟩
    · simpa [loveImpedanceMatrix_def] using hdetStar
    · exact hvStar_uniq u ⟨⟨hu_ioo.1.le, hu_ioo.2⟩, by simpa [loveImpedanceMatrix_def] using hu_det⟩
  refine ⟨hI, hDW, hμc, hex_uniq, fun v hv hdet ↦ ?_⟩
  obtain ⟨y₀, hy₀_ne, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  obtain ⟨hy₀0, hu3_zero⟩ :=
    thm_decoupled_love_wave_u3_eq_zero hI hDW hμc zero_lt_one hv.1.le hv.2 hker
  refine ⟨y₀, hy₀_ne, hker, hu3_zero, ?_⟩
  have hinv_pos : 0 < (Real.sqrt (M₀.ρ * M₀.j * M₀.μ_e * M₀.τ_c ^ 2))⁻¹ := by
    simp only [M₀, decoupledWitnessMaterial_ρ, decoupledWitnessMaterial_j,
      decoupledWitnessMaterial_μ_e, decoupledWitnessMaterial_τ_c]
    positivity
  have hy12 : y₀ 1 ≠ 0 ∨ y₀ 2 ≠ 0 := by
    by_contra! hboth
    exact hy₀_ne (by ext i; fin_cases i <;> simp [hy₀0, hboth.1, hboth.2])
  rcases hy12 with hy1 | hy2
  · have hz1 : loveDepthProfileZ M₀ 1 v y₀ 0 1 ≠ 0 := by
      rw [loveDepthProfileZ_zero]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
        Matrix.map_apply, Complex.coe_algebraMap,
        inertiaInvSqrtMatrix_apply_of_ne M₀ (by decide : (1 : Fin 3) ≠ 0),
        inertiaInvSqrtMatrix_apply_of_ne M₀ (by decide : (1 : Fin 3) ≠ 2),
        inertiaInvSqrtMatrix_apply_11,
        Complex.ofReal_zero, zero_mul, add_zero, zero_add]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hinv_pos.ne') hy1
    obtain ⟨x₁, hx₁⟩ := exists_x1_re_exp_unit_ne_zero hz1 v
    exact ⟨x₁, 0, Or.inl (by simpa [loveWaveTheta1_apply] using hx₁)⟩
  · have hz2 : loveDepthProfileZ M₀ 1 v y₀ 0 2 ≠ 0 := by
      rw [loveDepthProfileZ_zero]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
        Matrix.map_apply, Complex.coe_algebraMap,
        inertiaInvSqrtMatrix_apply_of_ne M₀ (by decide : (2 : Fin 3) ≠ 0),
        inertiaInvSqrtMatrix_apply_of_ne M₀ (by decide : (2 : Fin 3) ≠ 1),
        inertiaInvSqrtMatrix_apply_22,
        Complex.ofReal_zero, zero_mul, zero_add]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hinv_pos.ne') hy2
    obtain ⟨x₁, hx₁⟩ := exists_x1_re_exp_unit_ne_zero hz2 v
    exact ⟨x₁, 0, Or.inr (by simpa [loveWaveTheta2_apply] using hx₁)⟩

end Papers.arxiv_2505_11103
