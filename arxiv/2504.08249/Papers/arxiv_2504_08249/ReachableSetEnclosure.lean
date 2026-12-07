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

public import Papers.arxiv_2504_08249.TrajectoryCloseness
public import Papers.arxiv_2504_08249.MixedMonotoneEmbedding

/-!
# Minkowski-Sum Reachable-Set Over-Approximations

Formalization in Lean under standard Lean axioms of the Minkowski-sum reachable-set
over-approximations, their $\ell_\infty$ hyper-rectangular specializations, and end-to-end
mixed-monotone embedding reachability enclosures from Section 3.2 of Ajeyemi, Jafarpour, and
Dall'Anese, *Neural Network-assisted Interval Reachability for Systems with Control Barrier
Function-Based Safe Controllers* (`arXiv:2504.08249v1`).

## Main declarations

- **Finite-horizon Minkowski-sum and $\ell_\infty$ reachable-set enclosures (`[0, T]`)**:
  `filteredReachSet_subset_minkowskiSum_normBall`, `filteredReachSet_subset_Icc_linf`.
- **Global forward-time Minkowski-sum and $\ell_\infty$ reachable-set enclosures (`∀ t ≥ 0`)**:
  `filteredReachSet_subset_minkowskiSum_nonneg`,
  `filteredReachSet_subset_minkowskiSum_nonneg_of_assumption3`,
  `filteredReachSet_subset_Icc_linf_nonneg`.
- **End-to-end mixed-monotone embedding + Minkowski-sum reachable-set enclosures**:
  `filteredReachSet_subset_minkowskiSum_repairedEmbedding`,
  `filteredReachSet_subset_Icc_repairedEmbedding_linf`,
  `filteredReachSet_subset_minkowskiSum_repairedEmbedding_nonneg`,
  `filteredReachSet_subset_Icc_repairedEmbedding_linf_nonneg`.

## Source correspondence

- `main.tex` (`arXiv:2504.08249v1`), Section 3.2, Theorem 2
  (Eq. (11), lines 307–321) and $\ell_\infty$ box-ball
  identity (lines 323–324):
  - Repaired Theorem 2 (Eq. (11)):
    `filteredReachSet_subset_minkowskiSum_normBall`,
    `filteredReachSet_subset_minkowskiSum_nonneg`,
    `filteredReachSet_subset_minkowskiSum_nonneg_of_assumption3`, and
    `filteredReachSet_subset_minkowskiSum_repairedEmbedding`.
  - $\ell_\infty$ hyper-rectangular Minkowski-sum formula
    $[\underline{x}_{\mathrm{nn}}(t), \overline{x}_{\mathrm{nn}}(t)] \oplus
    \mathcal{B}_\infty(r_t, 0) = [\underline{x}_{\mathrm{nn}}(t) - r_t,
    \overline{x}_{\mathrm{nn}}(t) + r_t]$ (lines 323–324):
    `filteredReachSet_subset_Icc_linf`, `filteredReachSet_subset_Icc_linf_nonneg`, and
    `filteredReachSet_subset_Icc_repairedEmbedding_linf`.
-/

public section

open Filter Set Topology
open scoped ENNReal Matrix Matrix.Norms.Elementwise NNReal Pointwise

namespace Papers.arxiv_2504_08249

/-! ### 1. Finite-Horizon Minkowski-Sum and $\ell_\infty$ Reachable-Set Enclosures -/

section FiniteHorizonReachableSet

/-- **Minkowski-sum reachable-set over-approximation (`[0, T]`)**: if `nnReachSet φ_nn t X₀` is
enclosed in `Set.Icc (x_nn_lo t) (x_nn_hi t)` and trajectories from `X₀` stay in `C` on `[0, T]`,
then `filteredReachSet φ_fs t X₀` is contained in the Minkowski sum of `[x_nn_lo(t), x_nn_hi(t)]`
and the `eX`-norm ball of radius `L_g * M_C * closenessGain c t` centered at `0`. -/
theorem filteredReachSet_subset_minkowskiSum_normBall {n m N L : ℕ} {X U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (sys : ControlAffineSystem n m) (κ : (Fin n → ℝ) → (Fin m → ℝ))
    (h : Fin N → (Fin n → ℝ) → ℝ) (α : Fin N → ℝ → ℝ)
    (ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ) (N_nn : (Fin n → ℝ) → (Fin m → ℝ))
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eU : (Fin m → ℝ) ≃ₗ[ℝ] U)
    {C X₀ : Set (Fin n → ℝ)} {T M_C L_g : ℝ}
    (hMC : ∀ z ∈ C, ‖eU (N_nn z - cbfFilter sys κ h α ℓ z)‖ ≤ M_C)
    (hLg : ∀ z ∈ C, inducedMatrixNorm eX eU (sys.inputMatrix z) ≤ L_g)
    {c : ℝ → ℝ} (hc_cont : ContinuousOn c (Set.Icc 0 T))
    (hc_osLip : ∀ t ∈ Set.Icc 0 T,
      normedOsLipOn eX (nnControlledField (sys.nominalField κ) sys.inputMatrix N_nn) C ≤
        (c t : EReal))
    {φ_fs φ_nn : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ_fs_init : ∀ x₀ ∈ X₀, φ_fs 0 x₀ = x₀)
    (hφ_nn_init : ∀ x₀ ∈ X₀, φ_nn 0 x₀ = x₀)
    (hφ_fs_mem : ∀ x₀ ∈ X₀, ∀ t ∈ Set.Icc 0 T, φ_fs t x₀ ∈ C)
    (hφ_nn_mem : ∀ x₀ ∈ X₀, ∀ t ∈ Set.Icc 0 T, φ_nn t x₀ ∈ C)
    (hφ_fs_deriv : ∀ x₀ ∈ X₀, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s ↦ φ_fs s x₀) (filteredField sys κ h α ℓ (φ_fs t x₀))
        (Set.Icc 0 T) t)
    (hφ_nn_deriv : ∀ x₀ ∈ X₀, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s ↦ φ_nn s x₀)
        (nnControlledField (sys.nominalField κ) sys.inputMatrix N_nn (φ_nn t x₀))
        (Set.Icc 0 T) t)
    {x_nn_lo x_nn_hi : ℝ → (Fin n → ℝ)}
    (h_nn_reach : ∀ t ∈ Set.Icc 0 T, nnReachSet φ_nn t X₀ ⊆ Set.Icc (x_nn_lo t) (x_nn_hi t))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    filteredReachSet φ_fs t X₀ ⊆
      minkowskiSum (Set.Icc (x_nn_lo t) (x_nn_hi t))
        (normBall eX (L_g * M_C * closenessGain c t) 0) := by
  rintro y hy
  obtain ⟨x₀, hx₀, rfl⟩ := mem_filteredReachSet_iff.mp hy
  rw [mem_minkowskiSum_iff]
  refine ⟨φ_nn t x₀, h_nn_reach t ht (mem_nnReachSet_iff.mpr ⟨x₀, hx₀, rfl⟩),
    φ_fs t x₀ - φ_nn t x₀, ?_, add_sub_cancel _ _⟩
  rw [mem_normBall_iff, sub_zero]
  exact closeness_of_solutions_osLip sys κ h α ℓ N_nn eX eU hMC hLg hc_cont hc_osLip
    ((hφ_fs_init x₀ hx₀).trans (hφ_nn_init x₀ hx₀).symm)
    (hφ_fs_mem x₀ hx₀) (hφ_nn_mem x₀ hx₀) (hφ_fs_deriv x₀ hx₀) (hφ_nn_deriv x₀ hx₀) ht

/-- **$\ell_\infty$ hyper-rectangular reachable-set over-approximation (`[0, T]`)**: under the
$\ell_\infty$ norm (`eX = LinearEquiv.refl ℝ (Fin n → ℝ)`), the Minkowski sum in
`filteredReachSet_subset_minkowskiSum_normBall` collapses to the bloated hyper-rectangle
`[x_nn_lo(t) - r_t, x_nn_hi(t) + r_t]`. -/
theorem filteredReachSet_subset_Icc_linf {n m N L : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (sys : ControlAffineSystem n m) (κ : (Fin n → ℝ) → (Fin m → ℝ))
    (h : Fin N → (Fin n → ℝ) → ℝ) (α : Fin N → ℝ → ℝ)
    (ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ) (N_nn : (Fin n → ℝ) → (Fin m → ℝ))
    (eU : (Fin m → ℝ) ≃ₗ[ℝ] U)
    {C X₀ : Set (Fin n → ℝ)} {T M_C L_g : ℝ}
    (hMC_nonneg : 0 ≤ M_C)
    (hMC : ∀ z ∈ C, ‖eU (N_nn z - cbfFilter sys κ h α ℓ z)‖ ≤ M_C)
    (hLg_nonneg : 0 ≤ L_g)
    (hLg : ∀ z ∈ C,
      inducedMatrixNorm (LinearEquiv.refl ℝ (Fin n → ℝ)) eU (sys.inputMatrix z) ≤ L_g)
    {c : ℝ → ℝ} (hc_cont : ContinuousOn c (Set.Icc 0 T))
    (hc_osLip : ∀ t ∈ Set.Icc 0 T,
      normedOsLipOn (LinearEquiv.refl ℝ (Fin n → ℝ))
        (nnControlledField (sys.nominalField κ) sys.inputMatrix N_nn) C ≤ (c t : EReal))
    {φ_fs φ_nn : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ_fs_init : ∀ x₀ ∈ X₀, φ_fs 0 x₀ = x₀)
    (hφ_nn_init : ∀ x₀ ∈ X₀, φ_nn 0 x₀ = x₀)
    (hφ_fs_mem : ∀ x₀ ∈ X₀, ∀ t ∈ Set.Icc 0 T, φ_fs t x₀ ∈ C)
    (hφ_nn_mem : ∀ x₀ ∈ X₀, ∀ t ∈ Set.Icc 0 T, φ_nn t x₀ ∈ C)
    (hφ_fs_deriv : ∀ x₀ ∈ X₀, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s ↦ φ_fs s x₀) (filteredField sys κ h α ℓ (φ_fs t x₀))
        (Set.Icc 0 T) t)
    (hφ_nn_deriv : ∀ x₀ ∈ X₀, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s ↦ φ_nn s x₀)
        (nnControlledField (sys.nominalField κ) sys.inputMatrix N_nn (φ_nn t x₀))
        (Set.Icc 0 T) t)
    {x_nn_lo x_nn_hi : ℝ → (Fin n → ℝ)}
    (hx_nn_order : ∀ t ∈ Set.Icc 0 T, x_nn_lo t ≤ x_nn_hi t)
    (h_nn_reach : ∀ t ∈ Set.Icc 0 T, nnReachSet φ_nn t X₀ ⊆ Set.Icc (x_nn_lo t) (x_nn_hi t))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    filteredReachSet φ_fs t X₀ ⊆
      Set.Icc (x_nn_lo t - fun _ ↦ L_g * M_C * closenessGain c t)
        (x_nn_hi t + fun _ ↦ L_g * M_C * closenessGain c t) := by
  have hsub := filteredReachSet_subset_minkowskiSum_normBall sys κ h α ℓ N_nn
    (LinearEquiv.refl ℝ (Fin n → ℝ)) eU hMC hLg hc_cont hc_osLip hφ_fs_init hφ_nn_init
    hφ_fs_mem hφ_nn_mem hφ_fs_deriv hφ_nn_deriv h_nn_reach ht
  have hr_nonneg : 0 ≤ L_g * M_C * closenessGain c t :=
    mul_nonneg (mul_nonneg hLg_nonneg hMC_nonneg) (closenessGain_nonneg c ht.1)
  rwa [normBall_refl_eq_closedBall,
    Icc_minkowskiSum_closedBall_zero_eq (hx_nn_order t ht) hr_nonneg] at hsub

end FiniteHorizonReachableSet

/-! ### 2. Global Forward-Time Minkowski-Sum and $\ell_\infty$ Enclosures (`∀ t ≥ 0`) -/

section GlobalReachableSet

/-- **Global forward-time Minkowski-sum reachable-set over-approximation (`∀ t ≥ 0`)**: on a
compact set `C` containing all forward trajectories of `φ_fs` and `φ_nn` from `X₀` on `[0, ∞)`,
`filteredReachSet φ_fs t X₀` is contained in
`minkowskiSum (Set.Icc (x_nn_lo t) (x_nn_hi t))
  (normBall eX (inputMatrixNormSup eX eU sys C * M_C * closenessGain c t) 0)` for every `t ≥ 0`. -/
theorem filteredReachSet_subset_minkowskiSum_nonneg {n m N L : ℕ} {X U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (sys : ControlAffineSystem n m) (κ : (Fin n → ℝ) → (Fin m → ℝ))
    (h : Fin N → (Fin n → ℝ) → ℝ) (α : Fin N → ℝ → ℝ)
    (ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ) (N_nn : (Fin n → ℝ) → (Fin m → ℝ))
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eU : (Fin m → ℝ) ≃ₗ[ℝ] U)
    {C X₀ : Set (Fin n → ℝ)} (hC_compact : IsCompact C) (hg_cont : ContinuousOn sys.inputMatrix C)
    {M_C : ℝ} (hMC : ∀ z ∈ C, ‖eU (N_nn z - cbfFilter sys κ h α ℓ z)‖ ≤ M_C)
    {c : ℝ → ℝ} (hc_cont : ContinuousOn c (Set.Ici 0))
    (hc_osLip : ∀ t ≥ 0,
      normedOsLipOn eX (nnControlledField (sys.nominalField κ) sys.inputMatrix N_nn) C ≤
        (c t : EReal))
    {φ_fs φ_nn : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ_fs_init : ∀ x₀ ∈ X₀, φ_fs 0 x₀ = x₀)
    (hφ_nn_init : ∀ x₀ ∈ X₀, φ_nn 0 x₀ = x₀)
    (hφ_fs_mem : ∀ x₀ ∈ X₀, ∀ t ∈ Set.Ici 0, φ_fs t x₀ ∈ C)
    (hφ_nn_mem : ∀ x₀ ∈ X₀, ∀ t ∈ Set.Ici 0, φ_nn t x₀ ∈ C)
    (hφ_fs_deriv : ∀ x₀ ∈ X₀, ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt (fun s ↦ φ_fs s x₀) (filteredField sys κ h α ℓ (φ_fs t x₀))
        (Set.Ici 0) t)
    (hφ_nn_deriv : ∀ x₀ ∈ X₀, ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt (fun s ↦ φ_nn s x₀)
        (nnControlledField (sys.nominalField κ) sys.inputMatrix N_nn (φ_nn t x₀))
        (Set.Ici 0) t)
    {x_nn_lo x_nn_hi : ℝ → (Fin n → ℝ)}
    (h_nn_reach : ∀ t ≥ 0, nnReachSet φ_nn t X₀ ⊆ Set.Icc (x_nn_lo t) (x_nn_hi t))
    {t : ℝ} (ht : 0 ≤ t) :
    filteredReachSet φ_fs t X₀ ⊆
      minkowskiSum (Set.Icc (x_nn_lo t) (x_nn_hi t))
        (normBall eX (inputMatrixNormSup eX eU sys C * M_C * closenessGain c t) 0) :=
  filteredReachSet_subset_minkowskiSum_normBall sys κ h α ℓ N_nn eX eU hMC
    (fun _ hz ↦ inducedMatrixNorm_le_inputMatrixNormSup eX eU sys hC_compact hg_cont hz)
    (hc_cont.mono Set.Icc_subset_Ici_self)
    (fun s hs ↦ hc_osLip s hs.1) hφ_fs_init hφ_nn_init
    (fun x₀ hx₀ s hs ↦ hφ_fs_mem x₀ hx₀ s hs.1)
    (fun x₀ hx₀ s hs ↦ hφ_nn_mem x₀ hx₀ s hs.1)
    (fun x₀ hx₀ s hs ↦ (hφ_fs_deriv x₀ hx₀ s hs.1).mono Set.Icc_subset_Ici_self)
    (fun x₀ hx₀ s hs ↦ (hφ_nn_deriv x₀ hx₀ s hs.1).mono Set.Icc_subset_Ici_self)
    (fun s hs ↦ h_nn_reach s hs.1)
    ⟨ht, le_rfl⟩

/-- **Global forward-time Minkowski-sum reachable-set enclosure under `SatisfiesAssumption3`
(`∀ t ≥ 0`)**: extracts `M_C ≥ 0` from `SatisfiesAssumption3` and applies
`filteredReachSet_subset_minkowskiSum_nonneg`. -/
theorem filteredReachSet_subset_minkowskiSum_nonneg_of_assumption3 {n m N L : ℕ} {X U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (sys : ControlAffineSystem n m) (κ : (Fin n → ℝ) → (Fin m → ℝ))
    (h : Fin N → (Fin n → ℝ) → ℝ) (α : Fin N → ℝ → ℝ)
    (ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ) (N_nn : (Fin n → ℝ) → (Fin m → ℝ))
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eU : (Fin m → ℝ) ≃ₗ[ℝ] U)
    (hA3 : SatisfiesAssumption3 sys κ h α ℓ N_nn)
    {C X₀ : Set (Fin n → ℝ)} (hC_compact : IsCompact C) (hg_cont : ContinuousOn sys.inputMatrix C)
    {c : ℝ → ℝ} (hc_cont : ContinuousOn c (Set.Ici 0))
    (hc_osLip : ∀ t ≥ 0,
      normedOsLipOn eX (nnControlledField (sys.nominalField κ) sys.inputMatrix N_nn) C ≤
        (c t : EReal))
    {φ_fs φ_nn : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ_fs_init : ∀ x₀ ∈ X₀, φ_fs 0 x₀ = x₀)
    (hφ_nn_init : ∀ x₀ ∈ X₀, φ_nn 0 x₀ = x₀)
    (hφ_fs_mem : ∀ x₀ ∈ X₀, ∀ t ∈ Set.Ici 0, φ_fs t x₀ ∈ C)
    (hφ_nn_mem : ∀ x₀ ∈ X₀, ∀ t ∈ Set.Ici 0, φ_nn t x₀ ∈ C)
    (hφ_fs_deriv : ∀ x₀ ∈ X₀, ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt (fun s ↦ φ_fs s x₀) (filteredField sys κ h α ℓ (φ_fs t x₀))
        (Set.Ici 0) t)
    (hφ_nn_deriv : ∀ x₀ ∈ X₀, ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt (fun s ↦ φ_nn s x₀)
        (nnControlledField (sys.nominalField κ) sys.inputMatrix N_nn (φ_nn t x₀))
        (Set.Ici 0) t)
    {x_nn_lo x_nn_hi : ℝ → (Fin n → ℝ)}
    (h_nn_reach : ∀ t ≥ 0, nnReachSet φ_nn t X₀ ⊆ Set.Icc (x_nn_lo t) (x_nn_hi t)) :
    ∃ M_C : ℝ, 0 ≤ M_C ∧
      (∀ z ∈ C, ‖eU (N_nn z - cbfFilter sys κ h α ℓ z)‖ ≤ M_C) ∧
      ∀ t ≥ 0, filteredReachSet φ_fs t X₀ ⊆
        minkowskiSum (Set.Icc (x_nn_lo t) (x_nn_hi t))
          (normBall eX (inputMatrixNormSup eX eU sys C * M_C * closenessGain c t) 0) := by
  obtain ⟨M_C, hMC_nonneg, hMC⟩ := hA3.exists_bound eU hC_compact
  exact ⟨M_C, hMC_nonneg, hMC, fun _ ht ↦
    filteredReachSet_subset_minkowskiSum_nonneg sys κ h α ℓ N_nn eX eU hC_compact hg_cont hMC
      hc_cont hc_osLip hφ_fs_init hφ_nn_init hφ_fs_mem hφ_nn_mem hφ_fs_deriv hφ_nn_deriv
      h_nn_reach ht⟩

/-- **Global forward-time $\ell_\infty$ hyper-rectangular reachable-set over-approximation
(`∀ t ≥ 0`)**: under `eX = LinearEquiv.refl ℝ (Fin n → ℝ)` on a nonempty compact set `C`,
`filteredReachSet φ_fs t X₀` is enclosed in `[x_nn_lo(t) - r_t, x_nn_hi(t) + r_t]` with
`r_t = inputMatrixNormSup (LinearEquiv.refl ℝ (Fin n → ℝ)) eU sys C * M_C * closenessGain c t`
for every `t ≥ 0`. -/
theorem filteredReachSet_subset_Icc_linf_nonneg {n m N L : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (sys : ControlAffineSystem n m) (κ : (Fin n → ℝ) → (Fin m → ℝ))
    (h : Fin N → (Fin n → ℝ) → ℝ) (α : Fin N → ℝ → ℝ)
    (ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ) (N_nn : (Fin n → ℝ) → (Fin m → ℝ))
    (eU : (Fin m → ℝ) ≃ₗ[ℝ] U)
    {C X₀ : Set (Fin n → ℝ)} (hC_ne : C.Nonempty) (hC_compact : IsCompact C)
    (hg_cont : ContinuousOn sys.inputMatrix C)
    {M_C : ℝ} (hMC_nonneg : 0 ≤ M_C)
    (hMC : ∀ z ∈ C, ‖eU (N_nn z - cbfFilter sys κ h α ℓ z)‖ ≤ M_C)
    {c : ℝ → ℝ} (hc_cont : ContinuousOn c (Set.Ici 0))
    (hc_osLip : ∀ t ≥ 0,
      normedOsLipOn (LinearEquiv.refl ℝ (Fin n → ℝ))
        (nnControlledField (sys.nominalField κ) sys.inputMatrix N_nn) C ≤ (c t : EReal))
    {φ_fs φ_nn : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ_fs_init : ∀ x₀ ∈ X₀, φ_fs 0 x₀ = x₀)
    (hφ_nn_init : ∀ x₀ ∈ X₀, φ_nn 0 x₀ = x₀)
    (hφ_fs_mem : ∀ x₀ ∈ X₀, ∀ t ∈ Set.Ici 0, φ_fs t x₀ ∈ C)
    (hφ_nn_mem : ∀ x₀ ∈ X₀, ∀ t ∈ Set.Ici 0, φ_nn t x₀ ∈ C)
    (hφ_fs_deriv : ∀ x₀ ∈ X₀, ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt (fun s ↦ φ_fs s x₀) (filteredField sys κ h α ℓ (φ_fs t x₀))
        (Set.Ici 0) t)
    (hφ_nn_deriv : ∀ x₀ ∈ X₀, ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt (fun s ↦ φ_nn s x₀)
        (nnControlledField (sys.nominalField κ) sys.inputMatrix N_nn (φ_nn t x₀))
        (Set.Ici 0) t)
    {x_nn_lo x_nn_hi : ℝ → (Fin n → ℝ)}
    (hx_nn_order : ∀ t ≥ 0, x_nn_lo t ≤ x_nn_hi t)
    (h_nn_reach : ∀ t ≥ 0, nnReachSet φ_nn t X₀ ⊆ Set.Icc (x_nn_lo t) (x_nn_hi t))
    {t : ℝ} (ht : 0 ≤ t) :
    filteredReachSet φ_fs t X₀ ⊆
      Set.Icc
        (x_nn_lo t - fun _ ↦
          inputMatrixNormSup (LinearEquiv.refl ℝ (Fin n → ℝ)) eU sys C * M_C * closenessGain c t)
        (x_nn_hi t + fun _ ↦
          inputMatrixNormSup (LinearEquiv.refl ℝ (Fin n → ℝ)) eU sys C * M_C * closenessGain c t) :=
  filteredReachSet_subset_Icc_linf sys κ h α ℓ N_nn eU hMC_nonneg hMC
    (inputMatrixNormSup_nonneg (LinearEquiv.refl ℝ (Fin n → ℝ)) eU sys hC_ne hC_compact hg_cont)
    (fun _ hz ↦ inducedMatrixNorm_le_inputMatrixNormSup
      (LinearEquiv.refl ℝ (Fin n → ℝ)) eU sys hC_compact hg_cont hz)
    (hc_cont.mono Set.Icc_subset_Ici_self)
    (fun s hs ↦ hc_osLip s hs.1) hφ_fs_init hφ_nn_init
    (fun x₀ hx₀ s hs ↦ hφ_fs_mem x₀ hx₀ s hs.1)
    (fun x₀ hx₀ s hs ↦ hφ_nn_mem x₀ hx₀ s hs.1)
    (fun x₀ hx₀ s hs ↦ (hφ_fs_deriv x₀ hx₀ s hs.1).mono Set.Icc_subset_Ici_self)
    (fun x₀ hx₀ s hs ↦ (hφ_nn_deriv x₀ hx₀ s hs.1).mono Set.Icc_subset_Ici_self)
    (fun s hs ↦ hx_nn_order s hs.1)
    (fun s hs ↦ h_nn_reach s hs.1)
    ⟨ht, le_rfl⟩

end GlobalReachableSet

/-! ### 3. End-to-End Mixed-Monotone Embedding Reachable-Set Over-Approximations -/

section EndToEndRepairedEmbedding

/-- **End-to-end reachable-set over-approximation via the repaired mixed-monotone embedding
system (`[0, T]`)**: combines `nnReachSet_subset_repairedEmbedding` with
`filteredReachSet_subset_minkowskiSum_normBall` on `Set.Icc Y_lo Y_hi`. -/
theorem filteredReachSet_subset_minkowskiSum_repairedEmbedding {n m N L : ℕ} {X U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (sys : ControlAffineSystem n m) (κ : (Fin n → ℝ) → (Fin m → ℝ))
    (h : Fin N → (Fin n → ℝ) → ℝ) (α : Fin N → ℝ → ℝ)
    (ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ) (N_nn : (Fin n → ℝ) → (Fin m → ℝ))
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eU : (Fin m → ℝ) ≃ₗ[ℝ] U)
    {Y_lo Y_hi : Fin n → ℝ}
    {F_tilde : InclusionMap n n} {G : MatrixInclusionMap n m} {A : AffineEnclosure n m}
    (hF : IsInclusionOn F_tilde (sys.nominalField κ) Y_lo Y_hi)
    (hG : IsMatrixInclusionOn G sys.inputMatrix Y_lo Y_hi)
    (hA : IsAffineEnclosureOn A N_nn Y_lo Y_hi)
    (hF_lip : LocallyLipschitzOn (Set.Icc Y_lo Y_hi)
      (nnControlledField (sys.nominalField κ) sys.inputMatrix N_nn))
    (hE_lip : LocallyLipschitzOn (Set.Icc Y_lo Y_hi ×ˢ Set.Icc Y_lo Y_hi)
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        (repairedEmbeddingLo F_tilde G A p.1 p.2, repairedEmbeddingHi F_tilde G A p.1 p.2)))
    {T M_C L_g : ℝ}
    (hMC : ∀ z ∈ Set.Icc Y_lo Y_hi, ‖eU (N_nn z - cbfFilter sys κ h α ℓ z)‖ ≤ M_C)
    (hLg : ∀ z ∈ Set.Icc Y_lo Y_hi, inducedMatrixNorm eX eU (sys.inputMatrix z) ≤ L_g)
    {c : ℝ → ℝ} (hc_cont : ContinuousOn c (Set.Icc 0 T))
    (hc_osLip : ∀ t ∈ Set.Icc 0 T,
      normedOsLipOn eX (nnControlledField (sys.nominalField κ) sys.inputMatrix N_nn)
        (Set.Icc Y_lo Y_hi) ≤ (c t : EReal))
    {x_lo_0 x_hi_0 : Fin n → ℝ} (hx0_box : x_lo_0 ≤ x_hi_0)
    {x_lo x_hi : ℝ → (Fin n → ℝ)} (hx_lo_0 : x_lo 0 = x_lo_0) (hx_hi_0 : x_hi 0 = x_hi_0)
    (hx_lo_mem : ∀ t ∈ Set.Icc 0 T, x_lo t ∈ Set.Icc Y_lo Y_hi)
    (hx_hi_mem : ∀ t ∈ Set.Icc 0 T, x_hi t ∈ Set.Icc Y_lo Y_hi)
    (hx_lo_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x_lo
      (repairedEmbeddingLo F_tilde G A (x_lo t) (x_hi t)) (Set.Icc 0 T) t)
    (hx_hi_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x_hi
      (repairedEmbeddingHi F_tilde G A (x_lo t) (x_hi t)) (Set.Icc 0 T) t)
    {φ_fs φ_nn : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ_fs_init : ∀ x₀ ∈ Set.Icc x_lo_0 x_hi_0, φ_fs 0 x₀ = x₀)
    (hφ_nn_init : ∀ x₀ ∈ Set.Icc x_lo_0 x_hi_0, φ_nn 0 x₀ = x₀)
    (hφ_fs_mem : ∀ x₀ ∈ Set.Icc x_lo_0 x_hi_0, ∀ t ∈ Set.Icc 0 T, φ_fs t x₀ ∈ Set.Icc Y_lo Y_hi)
    (hφ_nn_mem : ∀ x₀ ∈ Set.Icc x_lo_0 x_hi_0, ∀ t ∈ Set.Icc 0 T, φ_nn t x₀ ∈ Set.Icc Y_lo Y_hi)
    (hφ_fs_deriv : ∀ x₀ ∈ Set.Icc x_lo_0 x_hi_0, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s ↦ φ_fs s x₀) (filteredField sys κ h α ℓ (φ_fs t x₀))
        (Set.Icc 0 T) t)
    (hφ_nn_deriv : ∀ x₀ ∈ Set.Icc x_lo_0 x_hi_0, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s ↦ φ_nn s x₀)
        (nnControlledField (sys.nominalField κ) sys.inputMatrix N_nn (φ_nn t x₀))
        (Set.Icc 0 T) t) :
    ∀ t ∈ Set.Icc 0 T,
      x_lo t ≤ x_hi t ∧
        filteredReachSet φ_fs t (Set.Icc x_lo_0 x_hi_0) ⊆
          minkowskiSum (Set.Icc (x_lo t) (x_hi t))
            (normBall eX (L_g * M_C * closenessGain c t) 0) := by
  have hemb := nnReachSet_subset_repairedEmbedding hF hG hA hF_lip hE_lip hx0_box
    hx_lo_0 hx_hi_0 hx_lo_mem hx_hi_mem hx_lo_deriv hx_hi_deriv hφ_nn_init hφ_nn_mem hφ_nn_deriv
  intro t ht
  exact ⟨(hemb t ht).1,
    filteredReachSet_subset_minkowskiSum_normBall sys κ h α ℓ N_nn eX eU hMC hLg hc_cont
      hc_osLip hφ_fs_init hφ_nn_init hφ_fs_mem hφ_nn_mem hφ_fs_deriv hφ_nn_deriv
      (fun s hs ↦ (hemb s hs).2) ht⟩

/-- **End-to-end $\ell_\infty$ hyper-rectangular reachable-set over-approximation via the repaired
mixed-monotone embedding system (`[0, T]`)**. -/
theorem filteredReachSet_subset_Icc_repairedEmbedding_linf {n m N L : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (sys : ControlAffineSystem n m) (κ : (Fin n → ℝ) → (Fin m → ℝ))
    (h : Fin N → (Fin n → ℝ) → ℝ) (α : Fin N → ℝ → ℝ)
    (ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ) (N_nn : (Fin n → ℝ) → (Fin m → ℝ))
    (eU : (Fin m → ℝ) ≃ₗ[ℝ] U)
    {Y_lo Y_hi : Fin n → ℝ}
    {F_tilde : InclusionMap n n} {G : MatrixInclusionMap n m} {A : AffineEnclosure n m}
    (hF : IsInclusionOn F_tilde (sys.nominalField κ) Y_lo Y_hi)
    (hG : IsMatrixInclusionOn G sys.inputMatrix Y_lo Y_hi)
    (hA : IsAffineEnclosureOn A N_nn Y_lo Y_hi)
    (hF_lip : LocallyLipschitzOn (Set.Icc Y_lo Y_hi)
      (nnControlledField (sys.nominalField κ) sys.inputMatrix N_nn))
    (hE_lip : LocallyLipschitzOn (Set.Icc Y_lo Y_hi ×ˢ Set.Icc Y_lo Y_hi)
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        (repairedEmbeddingLo F_tilde G A p.1 p.2, repairedEmbeddingHi F_tilde G A p.1 p.2)))
    {T M_C L_g : ℝ}
    (hMC_nonneg : 0 ≤ M_C)
    (hMC : ∀ z ∈ Set.Icc Y_lo Y_hi, ‖eU (N_nn z - cbfFilter sys κ h α ℓ z)‖ ≤ M_C)
    (hLg_nonneg : 0 ≤ L_g)
    (hLg : ∀ z ∈ Set.Icc Y_lo Y_hi,
      inducedMatrixNorm (LinearEquiv.refl ℝ (Fin n → ℝ)) eU (sys.inputMatrix z) ≤ L_g)
    {c : ℝ → ℝ} (hc_cont : ContinuousOn c (Set.Icc 0 T))
    (hc_osLip : ∀ t ∈ Set.Icc 0 T,
      normedOsLipOn (LinearEquiv.refl ℝ (Fin n → ℝ))
        (nnControlledField (sys.nominalField κ) sys.inputMatrix N_nn)
        (Set.Icc Y_lo Y_hi) ≤ (c t : EReal))
    {x_lo_0 x_hi_0 : Fin n → ℝ} (hx0_box : x_lo_0 ≤ x_hi_0)
    {x_lo x_hi : ℝ → (Fin n → ℝ)} (hx_lo_0 : x_lo 0 = x_lo_0) (hx_hi_0 : x_hi 0 = x_hi_0)
    (hx_lo_mem : ∀ t ∈ Set.Icc 0 T, x_lo t ∈ Set.Icc Y_lo Y_hi)
    (hx_hi_mem : ∀ t ∈ Set.Icc 0 T, x_hi t ∈ Set.Icc Y_lo Y_hi)
    (hx_lo_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x_lo
      (repairedEmbeddingLo F_tilde G A (x_lo t) (x_hi t)) (Set.Icc 0 T) t)
    (hx_hi_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x_hi
      (repairedEmbeddingHi F_tilde G A (x_lo t) (x_hi t)) (Set.Icc 0 T) t)
    {φ_fs φ_nn : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ_fs_init : ∀ x₀ ∈ Set.Icc x_lo_0 x_hi_0, φ_fs 0 x₀ = x₀)
    (hφ_nn_init : ∀ x₀ ∈ Set.Icc x_lo_0 x_hi_0, φ_nn 0 x₀ = x₀)
    (hφ_fs_mem : ∀ x₀ ∈ Set.Icc x_lo_0 x_hi_0, ∀ t ∈ Set.Icc 0 T, φ_fs t x₀ ∈ Set.Icc Y_lo Y_hi)
    (hφ_nn_mem : ∀ x₀ ∈ Set.Icc x_lo_0 x_hi_0, ∀ t ∈ Set.Icc 0 T, φ_nn t x₀ ∈ Set.Icc Y_lo Y_hi)
    (hφ_fs_deriv : ∀ x₀ ∈ Set.Icc x_lo_0 x_hi_0, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s ↦ φ_fs s x₀) (filteredField sys κ h α ℓ (φ_fs t x₀))
        (Set.Icc 0 T) t)
    (hφ_nn_deriv : ∀ x₀ ∈ Set.Icc x_lo_0 x_hi_0, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s ↦ φ_nn s x₀)
        (nnControlledField (sys.nominalField κ) sys.inputMatrix N_nn (φ_nn t x₀))
        (Set.Icc 0 T) t) :
    ∀ t ∈ Set.Icc 0 T,
      x_lo t ≤ x_hi t ∧
        filteredReachSet φ_fs t (Set.Icc x_lo_0 x_hi_0) ⊆
          Set.Icc (x_lo t - fun _ ↦ L_g * M_C * closenessGain c t)
            (x_hi t + fun _ ↦ L_g * M_C * closenessGain c t) := by
  have hemb := nnReachSet_subset_repairedEmbedding hF hG hA hF_lip hE_lip hx0_box
    hx_lo_0 hx_hi_0 hx_lo_mem hx_hi_mem hx_lo_deriv hx_hi_deriv hφ_nn_init hφ_nn_mem hφ_nn_deriv
  intro t ht
  exact ⟨(hemb t ht).1,
    filteredReachSet_subset_Icc_linf sys κ h α ℓ N_nn eU hMC_nonneg hMC hLg_nonneg hLg hc_cont
      hc_osLip hφ_fs_init hφ_nn_init hφ_fs_mem hφ_nn_mem hφ_fs_deriv hφ_nn_deriv
      (fun s hs ↦ (hemb s hs).1) (fun s hs ↦ (hemb s hs).2) ht⟩

/-- **Global forward-time end-to-end reachable-set over-approximation via the repaired
mixed-monotone embedding system (`∀ t ≥ 0`)**: combines `Set.Icc Y_lo Y_hi` compactness and
`inputMatrixNormSup` with `filteredReachSet_subset_minkowskiSum_repairedEmbedding`. -/
theorem filteredReachSet_subset_minkowskiSum_repairedEmbedding_nonneg {n m N L : ℕ} {X U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (sys : ControlAffineSystem n m) (κ : (Fin n → ℝ) → (Fin m → ℝ))
    (h : Fin N → (Fin n → ℝ) → ℝ) (α : Fin N → ℝ → ℝ)
    (ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ) (N_nn : (Fin n → ℝ) → (Fin m → ℝ))
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eU : (Fin m → ℝ) ≃ₗ[ℝ] U)
    {Y_lo Y_hi : Fin n → ℝ} (hg_cont : ContinuousOn sys.inputMatrix (Set.Icc Y_lo Y_hi))
    {F_tilde : InclusionMap n n} {G : MatrixInclusionMap n m} {A : AffineEnclosure n m}
    (hF : IsInclusionOn F_tilde (sys.nominalField κ) Y_lo Y_hi)
    (hG : IsMatrixInclusionOn G sys.inputMatrix Y_lo Y_hi)
    (hA : IsAffineEnclosureOn A N_nn Y_lo Y_hi)
    (hF_lip : LocallyLipschitzOn (Set.Icc Y_lo Y_hi)
      (nnControlledField (sys.nominalField κ) sys.inputMatrix N_nn))
    (hE_lip : LocallyLipschitzOn (Set.Icc Y_lo Y_hi ×ˢ Set.Icc Y_lo Y_hi)
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        (repairedEmbeddingLo F_tilde G A p.1 p.2, repairedEmbeddingHi F_tilde G A p.1 p.2)))
    {M_C : ℝ} (hMC : ∀ z ∈ Set.Icc Y_lo Y_hi, ‖eU (N_nn z - cbfFilter sys κ h α ℓ z)‖ ≤ M_C)
    {c : ℝ → ℝ} (hc_cont : ContinuousOn c (Set.Ici 0))
    (hc_osLip : ∀ t ≥ 0,
      normedOsLipOn eX (nnControlledField (sys.nominalField κ) sys.inputMatrix N_nn)
        (Set.Icc Y_lo Y_hi) ≤ (c t : EReal))
    {x_lo_0 x_hi_0 : Fin n → ℝ} (hx0_box : x_lo_0 ≤ x_hi_0)
    {x_lo x_hi : ℝ → (Fin n → ℝ)} (hx_lo_0 : x_lo 0 = x_lo_0) (hx_hi_0 : x_hi 0 = x_hi_0)
    (hx_lo_mem : ∀ t ∈ Set.Ici 0, x_lo t ∈ Set.Icc Y_lo Y_hi)
    (hx_hi_mem : ∀ t ∈ Set.Ici 0, x_hi t ∈ Set.Icc Y_lo Y_hi)
    (hx_lo_deriv : ∀ t ∈ Set.Ici 0, HasDerivWithinAt x_lo
      (repairedEmbeddingLo F_tilde G A (x_lo t) (x_hi t)) (Set.Ici 0) t)
    (hx_hi_deriv : ∀ t ∈ Set.Ici 0, HasDerivWithinAt x_hi
      (repairedEmbeddingHi F_tilde G A (x_lo t) (x_hi t)) (Set.Ici 0) t)
    {φ_fs φ_nn : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ_fs_init : ∀ x₀ ∈ Set.Icc x_lo_0 x_hi_0, φ_fs 0 x₀ = x₀)
    (hφ_nn_init : ∀ x₀ ∈ Set.Icc x_lo_0 x_hi_0, φ_nn 0 x₀ = x₀)
    (hφ_fs_mem : ∀ x₀ ∈ Set.Icc x_lo_0 x_hi_0, ∀ t ∈ Set.Ici 0, φ_fs t x₀ ∈ Set.Icc Y_lo Y_hi)
    (hφ_nn_mem : ∀ x₀ ∈ Set.Icc x_lo_0 x_hi_0, ∀ t ∈ Set.Ici 0, φ_nn t x₀ ∈ Set.Icc Y_lo Y_hi)
    (hφ_fs_deriv : ∀ x₀ ∈ Set.Icc x_lo_0 x_hi_0, ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt (fun s ↦ φ_fs s x₀) (filteredField sys κ h α ℓ (φ_fs t x₀))
        (Set.Ici 0) t)
    (hφ_nn_deriv : ∀ x₀ ∈ Set.Icc x_lo_0 x_hi_0, ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt (fun s ↦ φ_nn s x₀)
        (nnControlledField (sys.nominalField κ) sys.inputMatrix N_nn (φ_nn t x₀))
        (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    x_lo t ≤ x_hi t ∧
      filteredReachSet φ_fs t (Set.Icc x_lo_0 x_hi_0) ⊆
        minkowskiSum (Set.Icc (x_lo t) (x_hi t))
          (normBall eX
            (inputMatrixNormSup eX eU sys (Set.Icc Y_lo Y_hi) * M_C * closenessGain c t) 0) :=
  filteredReachSet_subset_minkowskiSum_repairedEmbedding sys κ h α ℓ N_nn eX eU hF hG hA
    hF_lip hE_lip hMC
    (fun _ hz ↦ inducedMatrixNorm_le_inputMatrixNormSup eX eU sys isCompact_Icc hg_cont hz)
    (hc_cont.mono Set.Icc_subset_Ici_self)
    (fun s hs ↦ hc_osLip s hs.1) hx0_box hx_lo_0 hx_hi_0
    (fun s hs ↦ hx_lo_mem s hs.1) (fun s hs ↦ hx_hi_mem s hs.1)
    (fun s hs ↦ (hx_lo_deriv s hs.1).mono Set.Icc_subset_Ici_self)
    (fun s hs ↦ (hx_hi_deriv s hs.1).mono Set.Icc_subset_Ici_self)
    hφ_fs_init hφ_nn_init
    (fun x₀ hx₀ s hs ↦ hφ_fs_mem x₀ hx₀ s hs.1)
    (fun x₀ hx₀ s hs ↦ hφ_nn_mem x₀ hx₀ s hs.1)
    (fun x₀ hx₀ s hs ↦ (hφ_fs_deriv x₀ hx₀ s hs.1).mono Set.Icc_subset_Ici_self)
    (fun x₀ hx₀ s hs ↦ (hφ_nn_deriv x₀ hx₀ s hs.1).mono Set.Icc_subset_Ici_self)
    t ⟨ht, le_rfl⟩

/-- **Global forward-time end-to-end $\ell_\infty$ hyper-rectangular reachable-set
over-approximation via the repaired mixed-monotone embedding system (`∀ t ≥ 0`)**. -/
theorem filteredReachSet_subset_Icc_repairedEmbedding_linf_nonneg {n m N L : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (sys : ControlAffineSystem n m) (κ : (Fin n → ℝ) → (Fin m → ℝ))
    (h : Fin N → (Fin n → ℝ) → ℝ) (α : Fin N → ℝ → ℝ)
    (ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ) (N_nn : (Fin n → ℝ) → (Fin m → ℝ))
    (eU : (Fin m → ℝ) ≃ₗ[ℝ] U)
    {Y_lo Y_hi : Fin n → ℝ} (hY_box : Y_lo ≤ Y_hi)
    (hg_cont : ContinuousOn sys.inputMatrix (Set.Icc Y_lo Y_hi))
    {F_tilde : InclusionMap n n} {G : MatrixInclusionMap n m} {A : AffineEnclosure n m}
    (hF : IsInclusionOn F_tilde (sys.nominalField κ) Y_lo Y_hi)
    (hG : IsMatrixInclusionOn G sys.inputMatrix Y_lo Y_hi)
    (hA : IsAffineEnclosureOn A N_nn Y_lo Y_hi)
    (hF_lip : LocallyLipschitzOn (Set.Icc Y_lo Y_hi)
      (nnControlledField (sys.nominalField κ) sys.inputMatrix N_nn))
    (hE_lip : LocallyLipschitzOn (Set.Icc Y_lo Y_hi ×ˢ Set.Icc Y_lo Y_hi)
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        (repairedEmbeddingLo F_tilde G A p.1 p.2, repairedEmbeddingHi F_tilde G A p.1 p.2)))
    {M_C : ℝ} (hMC_nonneg : 0 ≤ M_C)
    (hMC : ∀ z ∈ Set.Icc Y_lo Y_hi, ‖eU (N_nn z - cbfFilter sys κ h α ℓ z)‖ ≤ M_C)
    {c : ℝ → ℝ} (hc_cont : ContinuousOn c (Set.Ici 0))
    (hc_osLip : ∀ t ≥ 0,
      normedOsLipOn (LinearEquiv.refl ℝ (Fin n → ℝ))
        (nnControlledField (sys.nominalField κ) sys.inputMatrix N_nn)
        (Set.Icc Y_lo Y_hi) ≤ (c t : EReal))
    {x_lo_0 x_hi_0 : Fin n → ℝ} (hx0_box : x_lo_0 ≤ x_hi_0)
    {x_lo x_hi : ℝ → (Fin n → ℝ)} (hx_lo_0 : x_lo 0 = x_lo_0) (hx_hi_0 : x_hi 0 = x_hi_0)
    (hx_lo_mem : ∀ t ∈ Set.Ici 0, x_lo t ∈ Set.Icc Y_lo Y_hi)
    (hx_hi_mem : ∀ t ∈ Set.Ici 0, x_hi t ∈ Set.Icc Y_lo Y_hi)
    (hx_lo_deriv : ∀ t ∈ Set.Ici 0, HasDerivWithinAt x_lo
      (repairedEmbeddingLo F_tilde G A (x_lo t) (x_hi t)) (Set.Ici 0) t)
    (hx_hi_deriv : ∀ t ∈ Set.Ici 0, HasDerivWithinAt x_hi
      (repairedEmbeddingHi F_tilde G A (x_lo t) (x_hi t)) (Set.Ici 0) t)
    {φ_fs φ_nn : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ_fs_init : ∀ x₀ ∈ Set.Icc x_lo_0 x_hi_0, φ_fs 0 x₀ = x₀)
    (hφ_nn_init : ∀ x₀ ∈ Set.Icc x_lo_0 x_hi_0, φ_nn 0 x₀ = x₀)
    (hφ_fs_mem : ∀ x₀ ∈ Set.Icc x_lo_0 x_hi_0, ∀ t ∈ Set.Ici 0, φ_fs t x₀ ∈ Set.Icc Y_lo Y_hi)
    (hφ_nn_mem : ∀ x₀ ∈ Set.Icc x_lo_0 x_hi_0, ∀ t ∈ Set.Ici 0, φ_nn t x₀ ∈ Set.Icc Y_lo Y_hi)
    (hφ_fs_deriv : ∀ x₀ ∈ Set.Icc x_lo_0 x_hi_0, ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt (fun s ↦ φ_fs s x₀) (filteredField sys κ h α ℓ (φ_fs t x₀))
        (Set.Ici 0) t)
    (hφ_nn_deriv : ∀ x₀ ∈ Set.Icc x_lo_0 x_hi_0, ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt (fun s ↦ φ_nn s x₀)
        (nnControlledField (sys.nominalField κ) sys.inputMatrix N_nn (φ_nn t x₀))
        (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    x_lo t ≤ x_hi t ∧
      filteredReachSet φ_fs t (Set.Icc x_lo_0 x_hi_0) ⊆
        Set.Icc
          (x_lo t - fun _ ↦
            inputMatrixNormSup (LinearEquiv.refl ℝ (Fin n → ℝ)) eU sys (Set.Icc Y_lo Y_hi) *
              M_C * closenessGain c t)
          (x_hi t + fun _ ↦
            inputMatrixNormSup (LinearEquiv.refl ℝ (Fin n → ℝ)) eU sys (Set.Icc Y_lo Y_hi) *
              M_C * closenessGain c t) :=
  filteredReachSet_subset_Icc_repairedEmbedding_linf sys κ h α ℓ N_nn eU hF hG hA hF_lip hE_lip
    hMC_nonneg hMC
    (inputMatrixNormSup_nonneg (LinearEquiv.refl ℝ (Fin n → ℝ)) eU sys
      (Set.nonempty_Icc.mpr hY_box) isCompact_Icc hg_cont)
    (fun _ hz ↦ inducedMatrixNorm_le_inputMatrixNormSup
      (LinearEquiv.refl ℝ (Fin n → ℝ)) eU sys isCompact_Icc hg_cont hz)
    (hc_cont.mono Set.Icc_subset_Ici_self)
    (fun s hs ↦ hc_osLip s hs.1) hx0_box hx_lo_0 hx_hi_0
    (fun s hs ↦ hx_lo_mem s hs.1) (fun s hs ↦ hx_hi_mem s hs.1)
    (fun s hs ↦ (hx_lo_deriv s hs.1).mono Set.Icc_subset_Ici_self)
    (fun s hs ↦ (hx_hi_deriv s hs.1).mono Set.Icc_subset_Ici_self)
    hφ_fs_init hφ_nn_init
    (fun x₀ hx₀ s hs ↦ hφ_fs_mem x₀ hx₀ s hs.1)
    (fun x₀ hx₀ s hs ↦ hφ_nn_mem x₀ hx₀ s hs.1)
    (fun x₀ hx₀ s hs ↦ (hφ_fs_deriv x₀ hx₀ s hs.1).mono Set.Icc_subset_Ici_self)
    (fun x₀ hx₀ s hs ↦ (hφ_nn_deriv x₀ hx₀ s hs.1).mono Set.Icc_subset_Ici_self)
    t ⟨ht, le_rfl⟩

end EndToEndRepairedEmbedding

end Papers.arxiv_2504_08249
