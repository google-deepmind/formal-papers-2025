module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ninoslav Truhar, Krešimir Veselić,
   "Damping optimization of discrete mechanical systems -- rod/string model", arXiv:2505.15640v1,
   https://arxiv.org/abs/2505.15640. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15640.PhaseSpaceCriteria
public import Papers.arxiv_2505_15640.StringChainModel
public import Papers.arxiv_2505_15640.RankOneLyapunov
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Modal Reduction of the Mass-Spring Chain and Primal-Dual Lyapunov Trace Formulas

Bridges the second-order uniform mass-spring chain (`Matrix.poissonTridiag n`) with single-damper
viscous damping (`Matrix.single k k 1`) to the modal rank-one damped oscillator
(`rankOneDampedMatrix`) (`arXiv:2505.15640v1`) and connects primal Lyapunov solutions
`A * X + X * Aᵀ = -Z` to the closed-form Veselić trace coefficients `stringEnergyA`,
`stringEnergyB`, `stringDispATrue`, and `stringDispB`.

## Main declarations

* Spatial-to-modal reduction (Eq. (5), Eqs. (28)–(29)):
  `stringPhaseSpaceMatrix`, `stringPhaseSpaceMatrix_eq_phaseSpaceMatrix`,
  `hasDerivAt_stringPhaseSpaceTransform`.
* Non-nodal damper positions and Hurwitz stability: `isHurwitzStable_stringPhaseSpaceMatrix`,
  `isHurwitzStable_stringPhaseSpaceMatrix_of_irrational`,
  `isHurwitzStable_stringPhaseSpaceMatrix_of_unitFraction`.
* Primal-dual Lyapunov solutions and band-cut projections (Eq. (56), Eq. (30), Eq. (69),
  Section 4 `Z_{(i₀, s)}`):
  `rankOnePrimalLyapSol`, `lyapunov_rankOnePrimalLyapSol`, `trace_rankOnePrimalLyapSol_eq`,
  `bandCutDiagWeight`, `energyBandCutProjection`, `displacementBandCutWeight`,
  `displacementBandCutProjection`, `trace_stringEnergyPrimalLyapSol`,
  `trace_stringDisplacementPrimalLyapSol`, `isLeast_trace_stringEnergyPrimalLyapSol`,
  `isLeast_trace_stringDisplacementPrimalLyapSol`.

## Source correspondence

* `OptDampPositMC2025.tex`:
  * Section 3.1 (Eq. (5), Eqs. (28)–(29), lines 207, 723–742):
    `stringPhaseSpaceMatrix`, `hasDerivAt_stringPhaseSpaceTransform`.
  * Section 3.3 (Eqs. (56), (30), (57), lines 768, 1121–1139):
    `rankOnePrimalLyapSol`, `lyapunov_rankOnePrimalLyapSol`, `energyBandCutProjection`,
    `trace_stringEnergyPrimalLyapSol`, `isLeast_trace_stringEnergyPrimalLyapSol`.
  * Section 3.4 (Eqs. (69), (70), lines 1279–1289):
    `displacementBandCutProjection`, `trace_stringDisplacementPrimalLyapSol`,
    `isLeast_trace_stringDisplacementPrimalLyapSol`.
  * Section 4 (lines 1428–1433): `bandCutDiagWeight`, `energyBandCutProjection`,
    `displacementBandCutProjection` for frequency windows `ω_{i₀+1} < … < ω_{i₀+s}`.
-/

public section

namespace Papers.arxiv_2505_15640

noncomputable section

open scoped Matrix

/-! ### 1. Spatial-to-Modal Phase-Space Reduction of the Mass-Spring Chain -/

section SpatialToModal

/-- First-order modal phase-space matrix `A(p, v, n)` for the `n`-mass string/rod chain with
continuous damper position `p` and viscosity `v`. -/
@[expose] def stringPhaseSpaceMatrix (n : ℕ) (v p : ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  rankOneDampedMatrix v (stringEigenfreq n) (stringModeVec n p)

theorem stringPhaseSpaceMatrix_def (n : ℕ) (v p : ℝ) :
    stringPhaseSpaceMatrix n v p =
      rankOneDampedMatrix v (stringEigenfreq n) (stringModeVec n p) := by rfl

/-- `stringPhaseSpaceMatrix n v p` is `phaseSpaceMatrix Ω C` with `Ω = diag(ω)` and
`C = v • (c(p) ⊗ c(p))`. -/
theorem stringPhaseSpaceMatrix_eq_phaseSpaceMatrix (n : ℕ) (v p : ℝ) :
    stringPhaseSpaceMatrix n v p =
      phaseSpaceMatrix (Matrix.diagonal (stringEigenfreq n))
        (v • Matrix.vecMulVec (stringModeVec n p) (stringModeVec n p)) := by rfl

/-- **First-order modal ODE reduction of the mass-spring chain**: for `0 < n` and a single viscous
damper `D = e_k e_kᵀ` at node `k : Fin n` (corresponding to `p = (k + 1) / n`), any trajectory
`x : ℝ → Fin n → ℝ` solving `x'' + (v • single k k 1) *ᵥ x' + poissonTridiag n *ᵥ x = 0`
transforms via `phaseSpaceTransform (diagonal (stringEigenfreq n)) (dstOneMatrix n)` into a
solution of `y' = stringPhaseSpaceMatrix n v ((k + 1) / n) *ᵥ y`. -/
theorem hasDerivAt_stringPhaseSpaceTransform {n : ℕ} (hn : 0 < n) (k : Fin n) (v : ℝ)
    {x x' x'' : ℝ → Fin n → ℝ} (hx : ∀ t : ℝ, HasDerivAt x (x' t) t)
    (hx' : ∀ t : ℝ, HasDerivAt x' (x'' t) t)
    (hode : ∀ t : ℝ,
      x'' t + (v • Matrix.single k k (1 : ℝ)) *ᵥ x' t + Matrix.poissonTridiag n *ᵥ x t = 0) :
    ∀ t : ℝ,
      HasDerivAt
        (fun s ↦ phaseSpaceTransform (Matrix.diagonal (stringEigenfreq n))
          (Matrix.dstOneMatrix n) (x s) (x' s))
        (stringPhaseSpaceMatrix n v (((k.1 + 1 : ℕ) : ℝ) / (n : ℝ)) *ᵥ
          phaseSpaceTransform (Matrix.diagonal (stringEigenfreq n))
            (Matrix.dstOneMatrix n) (x t) (x' t)) t := by
  have hK : (Matrix.dstOneMatrix n)ᵀ * Matrix.poissonTridiag n * Matrix.dstOneMatrix n =
      (Matrix.diagonal (stringEigenfreq n)) ^ 2 := by
    rw [dstOneMatrix_transpose_mul_poissonTridiag_mul_dstOneMatrix, sq,
      Matrix.diagonal_mul_diagonal]
    congr 1; ext j; ring
  have hM : (Matrix.dstOneMatrix n)ᵀ * (1 : Matrix (Fin n) (Fin n) ℝ) * Matrix.dstOneMatrix n = 1 :=
    dstOneMatrix_transpose_mul_one_mul_dstOneMatrix n
  have hΦ : IsUnit (Matrix.dstOneMatrix n) :=
    IsUnit.of_mul_eq_one (Matrix.dstOneMatrix n) (Matrix.dstOneMatrix_mul_self n)
  have hC : v • Matrix.vecMulVec (stringModeVec n (((k.1 + 1 : ℕ) : ℝ) / (n : ℝ)))
      (stringModeVec n (((k.1 + 1 : ℕ) : ℝ) / (n : ℝ))) =
      v • ((Matrix.dstOneMatrix n)ᵀ * Matrix.single k k (1 : ℝ) * Matrix.dstOneMatrix n) := by
    rw [dstOneMatrix_conj_single_eq_stringModeVec n hn k]
  have hode' : ∀ t : ℝ,
      (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x'' t +
        (v • Matrix.single k k (1 : ℝ)) *ᵥ x' t + Matrix.poissonTridiag n *ᵥ x t = 0 := by
    intro t; rw [Matrix.one_mulVec]; exact hode t
  rw [stringPhaseSpaceMatrix_eq_phaseSpaceMatrix]
  exact hasDerivAt_phaseSpaceTransform hK hM hΦ hC hx hx' hode'

end SpatialToModal

/-! ### 2. Non-Nodal Damper Positions and Hurwitz Stability -/

section NonNodalHurwitz

/-- For `0 < v` and any non-nodal position `p` (`∀ j : Fin n, stringModeVec n p j ≠ 0`),
`stringPhaseSpaceMatrix n v p` is Hurwitz stable. -/
theorem isHurwitzStable_stringPhaseSpaceMatrix {v p : ℝ} (hv : 0 < v) {n : ℕ}
    (hc : ∀ j : Fin n, stringModeVec n p j ≠ 0) :
    (stringPhaseSpaceMatrix n v p).IsHurwitzStable :=
  isHurwitzStable_rankOneDampedMatrix hv (stringEigenfreq_pos n)
    (strictMono_stringEigenfreq n).injective hc

/-- For `0 < v`, irrational `p`, and `0 < n`, `stringPhaseSpaceMatrix n v p` is Hurwitz stable. -/
theorem isHurwitzStable_stringPhaseSpaceMatrix_of_irrational {v p : ℝ} (hv : 0 < v)
    (hp : Irrational p) {n : ℕ} (hn : 0 < n) :
    (stringPhaseSpaceMatrix n v p).IsHurwitzStable :=
  isHurwitzStable_stringPhaseSpaceMatrix hv (stringModeVec_ne_zero_of_irrational hn hp)

/-- For `0 < v`, unit-fraction `p = 1 / q` (`2 ≤ q`), and `0 < n`,
`stringPhaseSpaceMatrix n v (1 / q)` is Hurwitz stable. -/
theorem isHurwitzStable_stringPhaseSpaceMatrix_of_unitFraction {v : ℝ} (hv : 0 < v)
    {q n : ℕ} (hq : 2 ≤ q) (hn : 0 < n) :
    (stringPhaseSpaceMatrix n v (1 / (q : ℝ))).IsHurwitzStable :=
  isHurwitzStable_stringPhaseSpaceMatrix hv (stringModeVec_ne_zero_of_unitFraction hn hq)

end NonNodalHurwitz

/-! ### 3. Primal-Dual Lyapunov Solutions and Band-Cut Projections -/

section PrimalDualLyapunov

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Primal Lyapunov solution solving `A * X_primal + X_primal * Aᵀ = -Z` for
`A = rankOneDampedMatrix v ω c`. -/
def rankOnePrimalLyapSol (v : ℝ) (ω c : ι → ℝ) (Z : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.lyapunovTransposeSolve (rankOneDampedMatrix v ω c)ᵀ (-Z)

/-- **Primal Lyapunov equation**: under `0 < v`, `∀ i, 0 < ω i`, `Function.Injective ω`, and
`∀ i, c i ≠ 0`, `X = rankOnePrimalLyapSol v ω c Z` solves `A * X + X * Aᵀ = -Z`. -/
theorem lyapunov_rankOnePrimalLyapSol {v : ℝ} {ω c : ι → ℝ}
    (hv : 0 < v) (hω : ∀ i, 0 < ω i) (hω_inj : Function.Injective ω) (hc : ∀ i, c i ≠ 0)
    (Z : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    rankOneDampedMatrix v ω c * rankOnePrimalLyapSol v ω c Z +
      rankOnePrimalLyapSol v ω c Z * (rankOneDampedMatrix v ω c)ᵀ = -Z := by
  have hstab := (isHurwitzStable_rankOneDampedMatrix hv hω hω_inj hc).transpose
  have h := hstab.mul_lyapunovTransposeSolve_add (-Z)
  rwa [Matrix.transpose_transpose, add_comm] at h

/-- **Primal-dual trace identity**: under `0 < v`, `∀ i, 0 < ω i`, `Function.Injective ω`, and
`∀ i, c i ≠ 0`, `(rankOnePrimalLyapSol v ω c Z).trace = (Z * rankOneLyapSol v ω c).trace`. -/
theorem trace_rankOnePrimalLyapSol_eq {v : ℝ} {ω c : ι → ℝ}
    (hv : 0 < v) (hω : ∀ i, 0 < ω i) (hω_inj : Function.Injective ω) (hc : ∀ i, c i ≠ 0)
    (Z : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    (rankOnePrimalLyapSol v ω c Z).trace = (Z * rankOneLyapSol v ω c).trace :=
  trace_dual_lyapunov_eq
    (rankOneLyapSol_lyapunov hv.ne' (fun i ↦ (hω i).ne')
      (fun i j hij ↦ hω_inj (by nlinarith [hω i, hω j, hij])) hc)
    (lyapunov_rankOnePrimalLyapSol hv hω hω_inj hc Z)

/-- Band-cut indicator weight selecting the `s` modes `{i₀, …, i₀ + s - 1}` in `Fin n`
(corresponding to `1`-based modes `ω_{i₀ + 1}, …, ω_{i₀ + s}`). -/
def bandCutDiagWeight (i₀ s n : ℕ) : Fin n → ℝ :=
  fun k ↦ if i₀ ≤ k.1 ∧ k.1 < i₀ + s then 1 else 0

theorem bandCutDiagWeight_apply (i₀ s n : ℕ) (k : Fin n) :
    bandCutDiagWeight i₀ s n k = if i₀ ≤ k.1 ∧ k.1 < i₀ + s then 1 else 0 := by rfl

theorem bandCutDiagWeight_nonneg (i₀ s n : ℕ) (k : Fin n) : 0 ≤ bandCutDiagWeight i₀ s n k := by
  dsimp only [bandCutDiagWeight]; split_ifs <;> norm_num

/-- Frequency-window projection `Z_{(i₀, s)} ⊕ Z_{(i₀, s)}` for the average total energy criterion
(Eq. (30) for `i₀ = 0`, and Section 4 lines 1428–1433 for general `i₀`). -/
def energyBandCutProjection (i₀ s n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal (bandCutDiagWeight i₀ s n)) 0 0
    (Matrix.diagonal (bandCutDiagWeight i₀ s n))

theorem energyBandCutProjection_def (i₀ s n : ℕ) :
    energyBandCutProjection i₀ s n =
      Matrix.fromBlocks (Matrix.diagonal (bandCutDiagWeight i₀ s n)) 0 0
        (Matrix.diagonal (bandCutDiagWeight i₀ s n)) := by rfl

/-- Frequency-window weight selecting the `s` modes `{i₀, …, i₀ + s - 1}` with displacement
weights `1 / ω_{k+1}²`. -/
def displacementBandCutWeight (i₀ s n : ℕ) : Fin n → ℝ :=
  fun k ↦ if i₀ ≤ k.1 ∧ k.1 < i₀ + s then 1 / stringEigenfreq n k ^ 2 else 0

theorem displacementBandCutWeight_apply (i₀ s n : ℕ) (k : Fin n) :
    displacementBandCutWeight i₀ s n k =
      if i₀ ≤ k.1 ∧ k.1 < i₀ + s then 1 / stringEigenfreq n k ^ 2 else 0 := by rfl

theorem displacementBandCutWeight_nonneg (i₀ s n : ℕ) (k : Fin n) :
    0 ≤ displacementBandCutWeight i₀ s n k := by
  dsimp only [displacementBandCutWeight]; split_ifs <;> positivity

/-- Frequency-window projection `diag(0_{i₀}, Ω_{(i₀, s)}⁻², 0_{n - i₀ - s}) ⊕ 0_n` for the total
average displacement criterion (Eq. (69) for `i₀ = 0`, and Section 4 for general `i₀`). -/
def displacementBandCutProjection (i₀ s n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal (displacementBandCutWeight i₀ s n)) 0 0 0

theorem displacementBandCutProjection_def (i₀ s n : ℕ) :
    displacementBandCutProjection i₀ s n =
      Matrix.fromBlocks (Matrix.diagonal (displacementBandCutWeight i₀ s n)) 0 0 0 := by rfl

private lemma sin_pi_div_two_mul_add_one_pos {n : ℕ} (hn : 0 < n) :
    0 < Real.sin (Real.pi / (2 * ((n : ℝ) + 1))) := by
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ (by positivity)]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  nlinarith [Real.pi_pos]

private lemma sin_mode_one_ne_zero_of_ne_zero {n : ℕ} (hn : 0 < n) {p : ℝ}
    (hc : stringModeVec n p ⟨0, hn⟩ ≠ 0) :
    Real.sin (Real.pi * (1 : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ≠ 0 := by
  rw [stringModeVec_def] at hc
  intro h0
  apply hc
  have harg : (((0 : ℕ) + 1 : ℕ) : ℝ) * p * (n : ℝ) * Real.pi / ((n : ℝ) + 1) =
      Real.pi * (1 : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1) := by push_cast; ring
  rw [harg, h0, mul_zero]

private lemma finset_Icc_one_eq_image_range (s : ℕ) :
    Finset.Icc 1 s = Finset.image (fun m ↦ m + 1) (Finset.range s) := by
  ext m
  simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hm1, hms⟩; exact ⟨m - 1, by omega, by omega⟩
  · rintro ⟨a, has, rfl⟩; omega

private lemma finset_Icc_erase_eq_image_univ_erase {s n k : ℕ} (hk : k < s) (hsn : s ≤ n) :
    (Finset.Icc 1 n).erase (k + 1) =
      Finset.image (fun j : Fin n ↦ j.1 + 1)
        (Finset.univ.erase ⟨k, lt_of_lt_of_le hk hsn⟩) := by
  ext m
  simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_image, Finset.mem_univ]
  constructor
  · rintro ⟨hm_ne, hm1, hmn⟩
    have hlt : m - 1 < n := by omega
    refine ⟨⟨m - 1, hlt⟩, ⟨?_, trivial⟩, by dsimp only; omega⟩
    intro heq
    have hval : m - 1 = k := congrArg Fin.val heq
    omega
  · rintro ⟨j, ⟨hj_ne, _⟩, rfl⟩
    refine ⟨?_, by omega, by omega⟩
    intro heq
    apply hj_ne
    ext; dsimp only; omega

private lemma sum_fin_eq_sum_range {n : ℕ} (f : Fin n → ℝ) (g : ℕ → ℝ)
    (hfg : ∀ (k : ℕ) (hk : k < n), f ⟨k, hk⟩ = g k) :
    ∑ k : Fin n, f k = ∑ k ∈ Finset.range n, g k :=
  Finset.sum_bij (fun (k : Fin n) _ ↦ k.1)
    (fun k _ ↦ Finset.mem_range.mpr k.isLt)
    (fun _ _ _ _ hab ↦ Fin.ext hab)
    (fun m hm ↦ ⟨⟨m, Finset.mem_range.mp hm⟩, Finset.mem_univ _, rfl⟩)
    (fun k _ ↦ hfg k.1 k.isLt)

private lemma veselicCoeffA_bandCut_zero {s n : ℕ} (hsn : s ≤ n) (p : ℝ) :
    veselicCoeffA (stringModeVec n p) (bandCutDiagWeight 0 s n) =
      veselicEnergyA s (fun k ↦ stringModeCoeffNat n k p) := by
  rw [veselicCoeffA_def, veselicEnergyA_def, finset_Icc_one_eq_image_range,
    Finset.sum_image (fun _ _ _ _ hab ↦ Nat.succ.inj hab),
    sum_fin_eq_sum_range _ (fun k ↦ 2 * cutoffIndicator s k / stringModeCoeffNat n (k + 1) p ^ 2)
      (fun k hk ↦ by simp [bandCutDiagWeight, cutoffIndicator_apply])]
  rw [← Finset.sum_subset (Finset.range_mono hsn)]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hks : k < s := Finset.mem_range.mp hk
    simp [cutoffIndicator_apply, hks]
  · intro k _ hks
    have hnot : ¬k < s := fun h ↦ hks (Finset.mem_range.mpr h)
    simp [cutoffIndicator_apply, hnot]

private lemma veselicCoeffB_bandCut_zero {s n : ℕ} (hsn : s ≤ n) (p : ℝ) :
    veselicCoeffB (stringEigenfreq n) (stringModeVec n p) (bandCutDiagWeight 0 s n) =
      veselicEnergyB s n (stringEigenfreqNat n) (fun k ↦ stringModeCoeffNat n k p) := by
  let term : ℕ → ℝ := fun k ↦
    cutoffIndicator s k * stringModeCoeffNat n (k + 1) p ^ 2 /
        (2 * stringEigenfreqNat n (k + 1) ^ 2) +
      cutoffIndicator s k *
        (∑ j ∈ (Finset.Icc 1 n).erase (k + 1),
            (3 * stringEigenfreqNat n (k + 1) ^ 2 * stringModeCoeffNat n j p ^ 2 +
              stringEigenfreqNat n (k + 1) ^ 2 * stringModeCoeffNat n (k + 1) p ^ 2 +
              stringEigenfreqNat n j ^ 2 * stringModeCoeffNat n j p ^ 2 +
              stringEigenfreqNat n j ^ 2 * stringModeCoeffNat n (k + 1) p ^ 2) /
              (stringEigenfreqNat n (k + 1) ^ 2 - stringEigenfreqNat n j ^ 2) ^ 2 +
          2 * (stringEigenfreqNat n (k + 1) ^ 2 / stringModeCoeffNat n (k + 1) p ^ 2) *
            (∑ j ∈ (Finset.Icc 1 n).erase (k + 1),
              stringModeCoeffNat n j p ^ 2 /
                (stringEigenfreqNat n (k + 1) ^ 2 - stringEigenfreqNat n j ^ 2)) ^ 2)
  have hL : veselicCoeffB (stringEigenfreq n) (stringModeVec n p) (bandCutDiagWeight 0 s n) =
      ∑ k ∈ Finset.range n, term k := by
    rw [veselicCoeffB_def]
    refine sum_fin_eq_sum_range _ term fun k hk ↦ ?_
    dsimp only [term]
    simp only [bandCutDiagWeight, cutoffIndicator_apply, stringEigenfreq_eq_stringEigenfreqNat]
    by_cases hks : k < s
    · rw [ite_eq_left (by omega), ite_eq_left hks,
        finset_Icc_erase_eq_image_univ_erase hks hsn,
        Finset.sum_image (fun _ _ _ _ hab ↦ Fin.ext (by omega)),
        Finset.sum_image (fun _ _ _ _ hab ↦ Fin.ext (by omega))]
      simp only [stringModeVec_eq_stringModeCoeffNat, one_mul]
    · simp [hks]
  have hsub : ∑ k ∈ Finset.range s, term k = ∑ k ∈ Finset.range n, term k := by
    refine Finset.sum_subset (Finset.range_mono hsn) fun k _ hks ↦ ?_
    have hnot : ¬k < s := fun h ↦ hks (Finset.mem_range.mpr h)
    simp [term, cutoffIndicator_apply, hnot]
  rw [hL, ← hsub, veselicEnergyB_def, veselicEnergyB1_def, veselicEnergyB2_def,
    veselicEnergyB3_def, finset_Icc_one_eq_image_range,
    Finset.sum_image (fun _ _ _ _ hab ↦ Nat.succ.inj hab),
    Finset.sum_image (fun _ _ _ _ hab ↦ Nat.succ.inj hab),
    Finset.sum_image (fun _ _ _ _ hab ↦ Nat.succ.inj hab),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hks : k < s := Finset.mem_range.mp hk
  dsimp only [term]
  simp only [cutoffIndicator_apply, Nat.succ_eq_add_one]
  rw [ite_eq_left hks]
  ring

private lemma veselicTopCoeffA_dispBandCut_zero {s n : ℕ} (hsn : s ≤ n) (p : ℝ) :
    veselicTopCoeffA (stringModeVec n p) (displacementBandCutWeight 0 s n) =
      veselicDispATrue s (stringEigenfreqNat n) (fun k ↦ stringModeCoeffNat n k p) := by
  rw [veselicTopCoeffA_def, veselicDispATrue_def, finset_Icc_one_eq_image_range,
    Finset.sum_image (fun _ _ _ _ hab ↦ Nat.succ.inj hab),
    sum_fin_eq_sum_range _ (fun k ↦
      cutoffIndicator s k * (1 / stringEigenfreqNat n (k + 1) ^ 2) /
        stringModeCoeffNat n (k + 1) p ^ 2)
      (fun k hk ↦ by
        simp only [displacementBandCutWeight, cutoffIndicator_apply,
          stringEigenfreq_eq_stringEigenfreqNat]
        by_cases hks : k < s
        · simp [hks]
        · simp [hks])]
  rw [← Finset.sum_subset (Finset.range_mono hsn)]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hks : k < s := Finset.mem_range.mp hk
    simp only [cutoffIndicator_apply, Nat.succ_eq_add_one, div_eq_mul_inv]
    rw [ite_eq_left hks]
    ring
  · intro k _ hks
    have hnot : ¬k < s := fun h ↦ hks (Finset.mem_range.mpr h)
    simp [cutoffIndicator_apply, hnot]

private lemma veselicTopCoeffB_dispBandCut_zero {s n : ℕ} (hsn : s ≤ n) (p : ℝ) :
    veselicTopCoeffB (stringEigenfreq n) (stringModeVec n p) (displacementBandCutWeight 0 s n) =
      veselicDispB s n (stringEigenfreqNat n) (fun k ↦ stringModeCoeffNat n k p) := by
  let term : ℕ → ℝ := fun k ↦
    cutoffIndicator s k *
      ((1 / stringEigenfreqNat n (k + 1) ^ 2) *
          (stringModeCoeffNat n (k + 1) p ^ 2 / (2 * stringEigenfreqNat n (k + 1) ^ 2)) +
        (1 / stringEigenfreqNat n (k + 1) ^ 2) *
          (∑ j ∈ (Finset.Icc 1 n).erase (k + 1),
              (2 * stringEigenfreqNat n (k + 1) ^ 2 * stringModeCoeffNat n j p ^ 2 +
                stringEigenfreqNat n (k + 1) ^ 2 * stringModeCoeffNat n (k + 1) p ^ 2) /
                (stringEigenfreqNat n (k + 1) ^ 2 - stringEigenfreqNat n j ^ 2) ^ 2 +
            (stringEigenfreqNat n (k + 1) ^ 2 / stringModeCoeffNat n (k + 1) p ^ 2) *
              (∑ j ∈ (Finset.Icc 1 n).erase (k + 1),
                stringModeCoeffNat n j p ^ 2 /
                  (stringEigenfreqNat n (k + 1) ^ 2 - stringEigenfreqNat n j ^ 2)) ^ 2))
  have hL :
      veselicTopCoeffB (stringEigenfreq n) (stringModeVec n p) (displacementBandCutWeight 0 s n) =
        ∑ k ∈ Finset.range n, term k := by
    rw [veselicTopCoeffB_def]
    refine sum_fin_eq_sum_range _ term fun k hk ↦ ?_
    dsimp only [term]
    simp only [displacementBandCutWeight, cutoffIndicator_apply,
      stringEigenfreq_eq_stringEigenfreqNat]
    by_cases hks : k < s
    · rw [ite_eq_left (by omega), ite_eq_left hks,
        finset_Icc_erase_eq_image_univ_erase hks hsn,
        Finset.sum_image (fun _ _ _ _ hab ↦ Fin.ext (by omega)),
        Finset.sum_image (fun _ _ _ _ hab ↦ Fin.ext (by omega))]
      simp only [stringModeVec_eq_stringModeCoeffNat]
      ring
    · simp [hks]
  have hsub : ∑ k ∈ Finset.range s, term k = ∑ k ∈ Finset.range n, term k := by
    refine Finset.sum_subset (Finset.range_mono hsn) fun k _ hks ↦ ?_
    have hnot : ¬k < s := fun h ↦ hks (Finset.mem_range.mpr h)
    simp [term, cutoffIndicator_apply, hnot]
  rw [hL, ← hsub, veselicDispB_def, veselicDispB1_def, veselicDispB2_def,
    veselicDispB3_def, finset_Icc_one_eq_image_range,
    Finset.sum_image (fun _ _ _ _ hab ↦ Nat.succ.inj hab),
    Finset.sum_image (fun _ _ _ _ hab ↦ Nat.succ.inj hab),
    Finset.sum_image (fun _ _ _ _ hab ↦ Nat.succ.inj hab),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hks : k < s := Finset.mem_range.mp hk
  dsimp only [term]
  simp only [cutoffIndicator_apply, hks, ↓reduceIte, one_mul, Nat.succ_eq_add_one]
  ring

private lemma stringEigenfreq_sq_injective (n : ℕ) :
    Function.Injective (fun j : Fin n ↦ stringEigenfreq n j ^ 2) := by
  have hω := stringEigenfreq_pos n
  have hω_inj := (strictMono_stringEigenfreq n).injective
  exact fun i j hij ↦ hω_inj (by nlinarith [hω i, hω j, hij])

/-- **Exact finite-`n` primal Lyapunov trace for the average total energy criterion**:
for `0 < v`, `s ≤ n`, and `∀ j : Fin n, stringModeVec n p j ≠ 0`,
`tr(X(p, v, s)) = stringEnergyA s n p / v + stringEnergyB s n p * v`. -/
theorem trace_stringEnergyPrimalLyapSol {v p : ℝ} (hv : 0 < v) {s n : ℕ}
    (hsn : s ≤ n) (hc : ∀ j : Fin n, stringModeVec n p j ≠ 0) :
    (rankOnePrimalLyapSol v (stringEigenfreq n) (stringModeVec n p)
      (energyBandCutProjection 0 s n)).trace =
      stringEnergyA s n p / v + stringEnergyB s n p * v := by
  rw [trace_rankOnePrimalLyapSol_eq hv (stringEigenfreq_pos n)
    (strictMono_stringEigenfreq n).injective hc]
  dsimp only [energyBandCutProjection]
  rw [trace_diag_mul_rankOneLyapSol hv.ne' (fun j ↦ (stringEigenfreq_pos n j).ne')
    (stringEigenfreq_sq_injective n) hc,
    veselicCoeffA_bandCut_zero hsn p, veselicCoeffB_bandCut_zero hsn p,
    veselicEnergyA_eq_stringEnergyA, veselicEnergyB_eq_stringEnergyB]

/-- **Exact finite-`n` primal Lyapunov trace for the total average displacement criterion**:
for `0 < v`, `s ≤ n`, and `∀ j : Fin n, stringModeVec n p j ≠ 0`,
`tr(X_disp(p, v, s)) = stringDispATrue s n p / v + stringDispB s n p * v`. -/
theorem trace_stringDisplacementPrimalLyapSol {v p : ℝ} (hv : 0 < v) {s n : ℕ}
    (hsn : s ≤ n) (hc : ∀ j : Fin n, stringModeVec n p j ≠ 0) :
    (rankOnePrimalLyapSol v (stringEigenfreq n) (stringModeVec n p)
      (displacementBandCutProjection 0 s n)).trace =
      stringDispATrue s n p / v + stringDispB s n p * v := by
  rw [trace_rankOnePrimalLyapSol_eq hv (stringEigenfreq_pos n)
    (strictMono_stringEigenfreq n).injective hc]
  dsimp only [displacementBandCutProjection]
  rw [trace_topDiag_mul_rankOneLyapSol hv.ne' (fun j ↦ (stringEigenfreq_pos n j).ne')
    (stringEigenfreq_sq_injective n) hc,
    veselicTopCoeffA_dispBandCut_zero hsn p, veselicTopCoeffB_dispBandCut_zero hsn p,
    veselicDispATrue_eq_stringDispATrue, veselicDispB_eq_stringDispB hsn p]

/-- **Minimal finite-`n` primal trace for the average total energy criterion**:
`min_{v > 0} tr(X(p, v, s)) = 2 * √(stringEnergyA s n p * stringEnergyB s n p)`. -/
theorem isLeast_trace_stringEnergyPrimalLyapSol {p : ℝ} {s n : ℕ}
    (hs : 1 ≤ s) (hsn : s ≤ n) (hc : ∀ j : Fin n, stringModeVec n p j ≠ 0) :
    IsLeast
      ((fun v ↦ (rankOnePrimalLyapSol v (stringEigenfreq n) (stringModeVec n p)
        (energyBandCutProjection 0 s n)).trace) '' Set.Ioi 0)
      (2 * Real.sqrt (stringEnergyA s n p * stringEnergyB s n p)) := by
  have hn : 0 < n := lt_of_lt_of_le hs hsn
  have himg :
      (fun v ↦ (rankOnePrimalLyapSol v (stringEigenfreq n) (stringModeVec n p)
          (energyBandCutProjection 0 s n)).trace) '' Set.Ioi 0 =
        (fun v ↦ (Matrix.fromBlocks (Matrix.diagonal (bandCutDiagWeight 0 s n)) 0 0
          (Matrix.diagonal (bandCutDiagWeight 0 s n)) *
            rankOneLyapSol v (stringEigenfreq n) (stringModeVec n p)).trace) '' Set.Ioi 0 :=
    Set.image_congr fun v (hv : 0 < v) ↦ by
      rw [trace_rankOnePrimalLyapSol_eq hv (stringEigenfreq_pos n)
        (strictMono_stringEigenfreq n).injective hc, energyBandCutProjection]
  have hcoeffA : veselicCoeffA (stringModeVec n p) (bandCutDiagWeight 0 s n) =
      stringEnergyA s n p := by
    rw [veselicCoeffA_bandCut_zero hsn p, veselicEnergyA_eq_stringEnergyA]
  have hcoeffB : veselicCoeffB (stringEigenfreq n) (stringModeVec n p) (bandCutDiagWeight 0 s n) =
      stringEnergyB s n p := by
    rw [veselicCoeffB_bandCut_zero hsn p, veselicEnergyB_eq_stringEnergyB]
  rw [himg, ← hcoeffA, ← hcoeffB]
  exact isLeast_trace_diag_mul_rankOneLyapSol (fun j ↦ (stringEigenfreq_pos n j).ne')
    (stringEigenfreq_sq_injective n) hc (bandCutDiagWeight_nonneg 0 s n)
    ⟨⟨0, hn⟩, by simp [bandCutDiagWeight, show 0 < s by omega]⟩

/-- **Minimal finite-`n` primal trace for the total average displacement criterion**:
`min_{v > 0} tr(X_disp(p, v, s)) = 2 * √(stringDispATrue s n p * stringDispB s n p)`. -/
theorem isLeast_trace_stringDisplacementPrimalLyapSol {p : ℝ} {s n : ℕ}
    (hs : 1 ≤ s) (hsn : s ≤ n) (hc : ∀ j : Fin n, stringModeVec n p j ≠ 0) :
    IsLeast
      ((fun v ↦ (rankOnePrimalLyapSol v (stringEigenfreq n) (stringModeVec n p)
        (displacementBandCutProjection 0 s n)).trace) '' Set.Ioi 0)
      (2 * Real.sqrt (stringDispATrue s n p * stringDispB s n p)) := by
  have hn : 0 < n := lt_of_lt_of_le hs hsn
  have hlin :
      (fun v ↦ (rankOnePrimalLyapSol v (stringEigenfreq n) (stringModeVec n p)
          (displacementBandCutProjection 0 s n)).trace) '' Set.Ioi 0 =
        (fun v ↦ stringDispATrue s n p / v + stringDispB s n p * v) '' Set.Ioi 0 :=
    Set.image_congr fun v (hv : 0 < v) ↦
      trace_stringDisplacementPrimalLyapSol hv hsn hc
  have hω1 : 0 < Real.sin (Real.pi * (1 : ℝ) / (2 * ((n : ℝ) + 1))) := by
    simpa [mul_one] using sin_pi_div_two_mul_add_one_pos hn
  have hsin1 : Real.sin (Real.pi * (1 : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ≠ 0 :=
    sin_mode_one_ne_zero_of_ne_zero hn (hc ⟨0, hn⟩)
  have hposA : 0 < stringDispATrue s n p := by
    rw [stringDispATrue_def]
    refine Finset.sum_pos' (fun k _ ↦ by positivity) ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hs⟩, ?_⟩
    push_cast
    exact div_pos (by positivity)
      (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hω1)) (sq_pos_of_ne_zero hsin1))
  have hposB : 0 < stringDispB s n p := by
    rw [stringDispB_def, stringDispB1_def, stringDispB2_def, stringDispB3_def]
    have hb1 : 0 < ∑ k ∈ Finset.Icc 1 s,
        Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 /
          (16 * ((n : ℝ) + 1) * Real.sin (Real.pi * (k : ℝ) / (2 * ((n : ℝ) + 1))) ^ 4) := by
      refine Finset.sum_pos' (fun k _ ↦ by positivity)
        ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hs⟩, ?_⟩
      push_cast
      exact div_pos (sq_pos_of_ne_zero hsin1)
        (mul_pos (by positivity) (pow_pos hω1 4))
    have hb2 : 0 ≤ ∑ k ∈ Finset.Icc 1 s, ∑ j ∈ (Finset.Icc 1 n).erase k,
        (2 * Real.sin (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 +
          Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2) /
          (2 * ((n : ℝ) + 1) * (Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)) -
            Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))) ^ 2) :=
      Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
    have hb3 : 0 ≤ ∑ k ∈ Finset.Icc 1 s,
        (((n : ℝ) + 1) / (2 * Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2)) *
          (∑ j ∈ (Finset.Icc 1 n).erase k,
            Real.sin (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 /
              (((n : ℝ) + 1) * (Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)) -
                Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))))) ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ by positivity
    linarith
  rw [hlin]
  exact isLeast_div_add_mul hposA hposB

end PrimalDualLyapunov

end

end Papers.arxiv_2505_15640
