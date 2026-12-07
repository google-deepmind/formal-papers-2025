module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Victor Solo, "Tangent Space
   Parametrization for Stochastic Differential Equations on SO(n)", arXiv:2504.12650 (v1),
   https://arxiv.org/abs/2504.12650v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12650.Convergence
public import Papers.arxiv_2504_12650.Witnesses

/-!
# Concrete $\mathrm{SO}(3)$ Strong-Solution and Theorem 2 Convergence Witnesses

This module instantiates the global strong existence, pathwise uniqueness, and unconditional
**Theorem 2** convergence guarantees (`Papers.arxiv_2504_12650.Convergence`) on the two concrete
non-degenerate $\mathrm{SO}(3)$ ($n = 3, d = 3$) SDEs from Section V of Xi Wang and Victor Solo,
*Tangent Space Parametrization for Stochastic Differential Equations on SO(n)*
(`arXiv:2504.12650v1`), over the canonical 3D product Wiener space `MultiWienerSpace (Fin 3)`:

1. `exists_isSOItoSDESolution_brownianSO3` & `theorem2_brownianSO3_witness` (`Section V-A`,
   `eq:son_bm`).
2. `exists_isSOItoSDESolution_stateDepSO3` & `theorem2_stateDepSO3_witness` (`Section V-B`,
   `eq:sgd-s`).
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal Matrix.Norms.Frobenius

namespace Papers.arxiv_2504_12650

section StrongConvergenceWitnesses

/-- Unconditional global existence and uniqueness witness for Brownian motion on $\mathrm{SO}(3)$
(`Section V-A`, `eq:son_bm`) over 3D canonical Wiener space starting from $R_0 = I_3$. -/
theorem exists_isSOItoSDESolution_brownianSO3 :
    ∃ R : ℝ≥0 → MultiWienerSpace (Fin 3) → Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      Nonempty (IsSOItoSDESolution
        ((multiWienerFiltration (Fin 3)).ambientNullAugmentation (multiWienerMeasure (Fin 3)))
        (multiWienerCoord (κ := Fin 3)) (multiWienerMeasure (Fin 3))
        brownianSO3Drift brownianSO3Diff 1 R) ∧
      ∀ R' : ℝ≥0 → MultiWienerSpace (Fin 3) → Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        IsSOItoSDESolution
          ((multiWienerFiltration (Fin 3)).ambientNullAugmentation (multiWienerMeasure (Fin 3)))
          (multiWienerCoord (κ := Fin 3)) (multiWienerMeasure (Fin 3))
          brownianSO3Drift brownianSO3Diff 1 R' →
        ∀ᵐ ω ∂(multiWienerMeasure (Fin 3)), ∀ t : ℝ≥0, R t ω = R' t ω :=
  exists_unique_isSOItoSDESolution_ambientNullAugmentation
    isFilteredIndepPreBrownian_multiWienerCoord3 continuous_multiWienerCoord3
    isSkewTangentCoeff_brownianSO3 isFrobeniusLipschitzCoeff_brownianSO3
    isFrobeniusBoundedCoeff_brownianSO3 1

/-- Concrete **Theorem 2** witness for Brownian motion on $\mathrm{SO}(3)$ (`Section V-A`,
`eq:son_bm`) at $T = 1$ and $\epsilon = 1/2$. -/
theorem theorem2_brownianSO3_witness :
    ∃ R : ℝ≥0 → MultiWienerSpace (Fin 3) → Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      Nonempty (IsSOItoSDESolution
        ((multiWienerFiltration (Fin 3)).ambientNullAugmentation (multiWienerMeasure (Fin 3)))
        (multiWienerCoord (κ := Fin 3)) (multiWienerMeasure (Fin 3))
        brownianSO3Drift brownianSO3Diff 1 R) ∧
      ∃ C_thm2 : ℝ, 0 ≤ C_thm2 ∧ ∀ {M : ℕ}, 1 ≤ M →
        Integrable (fun ω ↦ sSup ((fun t ↦
          ‖(taspTraj brownianSO3Drift brownianSO3Diff 1 1 M
              (multiWienerCoord (κ := Fin 3)) t ω : Matrix (Fin 3) (Fin 3) ℝ) -
            (R (Real.toNNReal t) ω : Matrix (Fin 3) (Fin 3) ℝ)‖ ^ 2) ''
            Set.Icc 0 (1 : ℝ)))
          (multiWienerMeasure (Fin 3)) ∧
        ∫ ω, sSup ((fun t ↦
          ‖(taspTraj brownianSO3Drift brownianSO3Diff 1 1 M
              (multiWienerCoord (κ := Fin 3)) t ω : Matrix (Fin 3) (Fin 3) ℝ) -
            (R (Real.toNNReal t) ω : Matrix (Fin 3) (Fin 3) ℝ)‖ ^ 2) ''
            Set.Icc 0 (1 : ℝ))
          ∂(multiWienerMeasure (Fin 3)) ≤
          C_thm2 * (taspStepSize 1 M) ^ (1 - (1 / 2 : ℝ)) := by
  obtain ⟨R, hR, _, hconv⟩ := theorem2_tasp_strong_convergence
    isFilteredIndepPreBrownian_multiWienerCoord3
    continuous_multiWienerCoord3
    isSkewTangentCoeff_brownianSO3 isFrobeniusLipschitzCoeff_brownianSO3
    isFrobeniusBoundedCoeff_brownianSO3 1 (T := 1) one_pos (ε := 1 / 2)
    (by norm_num) (by norm_num)
  exact ⟨R, hR, hconv⟩

/-- Unconditional global existence and uniqueness witness for state-dependent noise on
$\mathrm{SO}(3)$ (`Section V-B`, `eq:sgd-s`) over 3D canonical Wiener space starting from
$R_0 = I_3$. -/
theorem exists_isSOItoSDESolution_stateDepSO3 :
    ∃ R : ℝ≥0 → MultiWienerSpace (Fin 3) → Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      Nonempty (IsSOItoSDESolution
        ((multiWienerFiltration (Fin 3)).ambientNullAugmentation (multiWienerMeasure (Fin 3)))
        (multiWienerCoord (κ := Fin 3)) (multiWienerMeasure (Fin 3))
        stateDepSO3Drift stateDepSO3Diff 1 R) ∧
      ∀ R' : ℝ≥0 → MultiWienerSpace (Fin 3) → Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        IsSOItoSDESolution
          ((multiWienerFiltration (Fin 3)).ambientNullAugmentation (multiWienerMeasure (Fin 3)))
          (multiWienerCoord (κ := Fin 3)) (multiWienerMeasure (Fin 3))
          stateDepSO3Drift stateDepSO3Diff 1 R' →
        ∀ᵐ ω ∂(multiWienerMeasure (Fin 3)), ∀ t : ℝ≥0, R t ω = R' t ω :=
  exists_unique_isSOItoSDESolution_ambientNullAugmentation
    isFilteredIndepPreBrownian_multiWienerCoord3 continuous_multiWienerCoord3
    isSkewTangentCoeff_stateDepSO3 isFrobeniusLipschitzCoeff_stateDepSO3
    isFrobeniusBoundedCoeff_stateDepSO3 1

/-- Concrete **Theorem 2** witness for state-dependent noise on $\mathrm{SO}(3)$ (`Section V-B`,
`eq:sgd-s`) at $T = 1$ and $\epsilon = 1/2$. -/
theorem theorem2_stateDepSO3_witness :
    ∃ R : ℝ≥0 → MultiWienerSpace (Fin 3) → Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      Nonempty (IsSOItoSDESolution
        ((multiWienerFiltration (Fin 3)).ambientNullAugmentation (multiWienerMeasure (Fin 3)))
        (multiWienerCoord (κ := Fin 3)) (multiWienerMeasure (Fin 3))
        stateDepSO3Drift stateDepSO3Diff 1 R) ∧
      ∃ C_thm2 : ℝ, 0 ≤ C_thm2 ∧ ∀ {M : ℕ}, 1 ≤ M →
        Integrable (fun ω ↦ sSup ((fun t ↦
          ‖(taspTraj stateDepSO3Drift stateDepSO3Diff 1 1 M
              (multiWienerCoord (κ := Fin 3)) t ω : Matrix (Fin 3) (Fin 3) ℝ) -
            (R (Real.toNNReal t) ω : Matrix (Fin 3) (Fin 3) ℝ)‖ ^ 2) ''
            Set.Icc 0 (1 : ℝ)))
          (multiWienerMeasure (Fin 3)) ∧
        ∫ ω, sSup ((fun t ↦
          ‖(taspTraj stateDepSO3Drift stateDepSO3Diff 1 1 M
              (multiWienerCoord (κ := Fin 3)) t ω : Matrix (Fin 3) (Fin 3) ℝ) -
            (R (Real.toNNReal t) ω : Matrix (Fin 3) (Fin 3) ℝ)‖ ^ 2) ''
            Set.Icc 0 (1 : ℝ))
          ∂(multiWienerMeasure (Fin 3)) ≤
          C_thm2 * (taspStepSize 1 M) ^ (1 - (1 / 2 : ℝ)) := by
  obtain ⟨R, hR, _, hconv⟩ := theorem2_tasp_strong_convergence
    isFilteredIndepPreBrownian_multiWienerCoord3
    continuous_multiWienerCoord3
    isSkewTangentCoeff_stateDepSO3 isFrobeniusLipschitzCoeff_stateDepSO3
    isFrobeniusBoundedCoeff_stateDepSO3 1 (T := 1) one_pos (ε := 1 / 2)
    (by norm_num) (by norm_num)
  exact ⟨R, hR, hconv⟩

end StrongConvergenceWitnesses

end Papers.arxiv_2504_12650
