module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Grazioli, Yukuan Hu, Eric Cancès,
   "Critical point search and linear response theory for computing electronic excitation
   energies of molecular systems. Part I: General framework, application to Hartree-Fock and
   DFT", arXiv:2506.16420 (v2), https://arxiv.org/abs/2506.16420, DOI:
   https://doi.org/10.1063/5.0302841. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2506_16420.AnalyticEigenpair
public import Papers.arxiv_2506_16420.FockSectorMatrix
public import Papers.arxiv_2506_16420.OrbitalFrames
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Analytic FCI Excitation Branches, General-`h` Lift, and H4 Overlap Identities

Formalizes the real-analytic ground (`\Psi_0`), singlet (`\Psi_S`), and triplet (`\Psi_T`)
FCI excitation branches of `\widehat{H}_\eta`, their first-order perturbative expansions
(Eq. `eqn:FCI_excitation_energy`), lifting to general one-body matrices `h` via `O(N_b)`
orbital transformations, and the rectangular H4 FCI dimension / overlap identities
(`arXiv:2506.16420v2`, Section 4.1 lines 720–736, Section 5.2 lines 936 & 982, Appendix A.1
lines 1022–1053) under standard Lean axioms.

## Source correspondence

* `LR_Kahler_v2.tex` (`arXiv:2506.16420v2`), Section 4.1
  (lines 720–736), Section 5.2 (lines 936, 982), and Appendix A.1 (lines 1022–1053).

## Formalization Notes

None (see `FockSlaterCondon` for the Section 4.1 / Appendix A.1 errata counterexamples).
-/
public section
noncomputable section
namespace Papers.arxiv_2506_16420

open Complex Matrix
open scoped Matrix.Norms.Frobenius Topology

private theorem inv_sqrt_two_sq_mul_two :
    (1 / Real.sqrt 2 : ℂ) * (1 / Real.sqrt 2 : ℂ) * 2 = 1 := by
  have hc : (1 / Real.sqrt 2 : ℂ) = (((1 / Real.sqrt 2 : ℝ) : ℂ)) := by push_cast; rfl
  have hsq : starRingEnd ℂ (1 / Real.sqrt 2 : ℂ) * (1 / Real.sqrt 2 : ℂ) = (1 / 2 : ℂ) := by
    rw [hc, Complex.conj_ofReal, ← Complex.ofReal_mul, div_mul_div_comm, one_mul,
      Real.mul_self_sqrt (by norm_num)]; push_cast; ring
  rw [hc, Complex.conj_ofReal] at hsq; rw [← hc] at hsq; rw [hsq]; norm_num

/-! ### 1. Real-Analytic FCI Branches and First-Order Excitation Energies -/

/-- First-order FCI singlet excitation energy `\omega_S^{\mathrm{FCI},(1)}`
(`LR_Kahler_v2.tex` Eq. `eqn:FCI_excitation_energy`, lines 730-733). -/
def fciSingletFirstOrder {Np Nb : ℕ} (_hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb)
    (V : TwoElectronIntegrals Nb) : ℝ :=
  let i : Fin Nb := ⟨Np - 1, by omega⟩; let a : Fin Nb := ⟨Np, hNb⟩
  ∑ j ∈ occBelow (Np - 1) Nb, V.antisym a a j j -
    ∑ j ∈ occBelow (Np - 1) Nb, V.antisym i i j j +
    ∑ j ∈ occBelow Np Nb, V a a j j - ∑ j ∈ occBelow Np Nb, V i i j j + V i a a i

/-- First-order FCI triplet excitation energy `\omega_T^{\mathrm{FCI},(1)}`
(`LR_Kahler_v2.tex` Eq. `eqn:FCI_excitation_energy`, lines 730-733). -/
def fciTripletFirstOrder {Np Nb : ℕ} (_hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb)
    (V : TwoElectronIntegrals Nb) : ℝ :=
  let i : Fin Nb := ⟨Np - 1, by omega⟩; let a : Fin Nb := ⟨Np, hNb⟩
  ∑ j ∈ occBelow (Np - 1) Nb, V.antisym a a j j -
    ∑ j ∈ occBelow (Np - 1) Nb, V.antisym i i j j +
    ∑ j ∈ occBelow Np Nb, V a a j j - ∑ j ∈ occBelow Np Nb, V i i j j - V i a a i

theorem fciSingletFirstOrder_def {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb)
    (V : TwoElectronIntegrals Nb) : fciSingletFirstOrder hNp hNb V =
      let i : Fin Nb := ⟨Np - 1, by omega⟩; let a : Fin Nb := ⟨Np, hNb⟩
      ∑ j ∈ occBelow (Np - 1) Nb, V.antisym a a j j -
        ∑ j ∈ occBelow (Np - 1) Nb, V.antisym i i j j +
        ∑ j ∈ occBelow Np Nb, V a a j j - ∑ j ∈ occBelow Np Nb, V i i j j + V i a a i := by rfl

theorem fciTripletFirstOrder_def {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb)
    (V : TwoElectronIntegrals Nb) : fciTripletFirstOrder hNp hNb V =
      let i : Fin Nb := ⟨Np - 1, by omega⟩; let a : Fin Nb := ⟨Np, hNb⟩
      ∑ j ∈ occBelow (Np - 1) Nb, V.antisym a a j j -
        ∑ j ∈ occBelow (Np - 1) Nb, V.antisym i i j j +
        ∑ j ∈ occBelow Np Nb, V a a j j - ∑ j ∈ occBelow Np Nb, V i i j j - V i a a i := by rfl

theorem fciSingletFirstOrder_sub_fciTripletFirstOrder {Np Nb : ℕ} (hNp : 1 ≤ Np)
    (hNb : Np + 1 ≤ Nb) (V : TwoElectronIntegrals Nb) :
    fciSingletFirstOrder hNp hNb V - fciTripletFirstOrder hNp hNb V =
      2 * V ⟨Np - 1, by omega⟩ ⟨Np, hNb⟩ ⟨Np, hNb⟩ ⟨Np - 1, by omega⟩ := by
  rw [fciSingletFirstOrder_def, fciTripletFirstOrder_def]; ring

theorem fciTripletFirstOrder_le_fciSingletFirstOrder {Np Nb : ℕ} (hNp : 1 ≤ Np)
    (hNb : Np + 1 ≤ Nb) (V : TwoElectronIntegrals Nb)
    (hV : 0 ≤ V ⟨Np - 1, by omega⟩ ⟨Np, hNb⟩ ⟨Np, hNb⟩ ⟨Np - 1, by omega⟩) :
    fciTripletFirstOrder hNp hNb V ≤ fciSingletFirstOrder hNp hNb V := by
  linarith [fciSingletFirstOrder_sub_fciTripletFirstOrder hNp hNb V]

private theorem occBelow_pred_eq_erase {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    occBelow (Np - 1) Nb = (occBelow Np Nb).erase ⟨Np - 1, by omega⟩ := by
  ext k; simp only [mem_occBelow, Finset.mem_erase, ne_eq, Fin.ext_iff]; omega

/-- Existence of real-analytic ground (`\Psi_0`), first-excited singlet (`\Psi_S`), and
first-excited triplet (`\Psi_T`) FCI branches of `\widehat{H}_\eta`, their spin/parity symmetries,
and first-order excitation energies (Section 4.1, lines 697-736; Appendix A.1, lines 1016-1053). -/
theorem exists_analytic_fci_excitation_branches {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb)
    (ε₀ : Fin Nb → ℝ) (hH : HasNonDegenerateOrbitalSums Np Nb ε₀)
    (V : TwoElectronIntegrals Nb) :
    ∃ δ > 0, ∃ E₀ E_S E_T : ℝ → ℝ,
      ∃ c₀ c_S : ℝ → EuclideanSpace ℂ (Fin (fciPlusDim Np Nb)),
      ∃ c_T : ℝ → EuclideanSpace ℂ (Fin (fciMinusDim Np Nb)),
      ∃ Ψ₀ Ψ_S Ψ_T : ℝ → FermionFockSpace Nb,
        AnalyticOnNhd ℝ E₀ (Metric.ball 0 δ) ∧ AnalyticOnNhd ℝ E_S (Metric.ball 0 δ) ∧
        AnalyticOnNhd ℝ E_T (Metric.ball 0 δ) ∧ AnalyticOnNhd ℝ c₀ (Metric.ball 0 δ) ∧
        AnalyticOnNhd ℝ c_S (Metric.ball 0 δ) ∧ AnalyticOnNhd ℝ c_T (Metric.ball 0 δ) ∧
        (∀ η, Ψ₀ η = fciPlusLift Np Nb (c₀ η)) ∧
        (∀ η, Ψ_S η = fciPlusLift Np Nb (c_S η)) ∧
        (∀ η, Ψ_T η = fciMinusLift Np Nb (c_T η)) ∧
        E₀ 0 = fciGroundEnergy0 (Np := Np) ε₀ ∧
        E_S 0 - E₀ 0 = fciFirstExcitationEnergy0 hNp hNb ε₀ ∧
        E_T 0 - E₀ 0 = fciFirstExcitationEnergy0 hNp hNb ε₀ ∧
        Ψ₀ 0 = fciGroundState0 (Nat.le_of_succ_le hNb) ∧
        Ψ_S 0 = fciSinglet0 hNp hNb ∧
        Ψ_T 0 = fciTriplet0 hNp hNb ∧
        fockSpinSq (Ψ₀ 0) = 0 ∧
        fockSpinSq (Ψ_S 0) = 0 ∧
        fockSpinSq (Ψ_T 0) = (2 : ℂ) • Ψ_T 0 ∧
        (∀ η ∈ Metric.ball 0 δ,
          fockInner (Ψ₀ η) (Ψ₀ η) = 1 ∧
          fockInner (Ψ_S η) (Ψ_S η) = 1 ∧
          fockInner (Ψ_T η) (Ψ_T η) = 1 ∧
          fockHamiltonian ε₀ V η (Ψ₀ η) = (E₀ η : ℂ) • Ψ₀ η ∧
          fockHamiltonian ε₀ V η (Ψ_S η) = (E_S η : ℂ) • Ψ_S η ∧
          fockHamiltonian ε₀ V η (Ψ_T η) = (E_T η : ℂ) • Ψ_T η ∧
          fockParity Np (Ψ₀ η) = Ψ₀ η ∧
          fockParity Np (Ψ_S η) = Ψ_S η ∧
          fockParity Np (Ψ_T η) = -Ψ_T η) ∧
        HasDerivAt (fun η ↦ E_S η - E₀ η) (fciSingletFirstOrder hNp hNb V) 0 ∧
        HasDerivAt (fun η ↦ E_T η - E₀ η) (fciTripletFirstOrder hNp hNb V) 0 ∧
        (0 < V ⟨Np - 1, by omega⟩ ⟨Np, hNb⟩ ⟨Np, hNb⟩ ⟨Np - 1, by omega⟩ →
          ∃ δ' > 0, δ' ≤ δ ∧ ∀ η ∈ Set.Ioo 0 δ', E_T η - E₀ η < E_S η - E₀ η) := by
  let k₀ := fciPlusGroundIdx (Nat.le_of_succ_le hNb)
  let kS := fciPlusHLIdx hNp hNb; let kT := fciMinusHLIdx hNp hNb
  obtain ⟨δ₀, hδ₀, E₀, c₀, hE₀_ana, hc₀_ana, hE₀0, hc₀0, hEig₀, hDeriv₀⟩ :=
    exists_analytic_simple_eigenpair (fciPlusMatrix Np ε₀ V) (analyticAt_fciPlusMatrix Np ε₀ V)
      (fciPlusMatrix_isHermitian Np ε₀ V) (fciPlusEnergy0 Np ε₀)
      (fciPlusMatrix_zero Np ε₀ V) k₀
      (fun k hk ↦ (fciPlusEnergy0_ground_lt hNp hNb hH hk).ne')
  obtain ⟨δS, hδS, E_S, c_S, hES_ana, hcS_ana, hES0, hcS0, hEigS, hDerivS⟩ :=
    exists_analytic_simple_eigenpair (fciPlusMatrix Np ε₀ V) (analyticAt_fciPlusMatrix Np ε₀ V)
      (fciPlusMatrix_isHermitian Np ε₀ V) (fciPlusEnergy0 Np ε₀)
      (fciPlusMatrix_zero Np ε₀ V) kS (fun k hk ↦ fciPlusEnergy0_singlet_ne hNp hNb hH hk)
  obtain ⟨δT, hδT, E_T, c_T, hET_ana, hcT_ana, hET0, hcT0, hEigT, hDerivT⟩ :=
    exists_analytic_simple_eigenpair (fciMinusMatrix Np ε₀ V) (analyticAt_fciMinusMatrix Np ε₀ V)
      (fciMinusMatrix_isHermitian Np ε₀ V) (fciMinusEnergy0 Np ε₀)
      (fciMinusMatrix_zero Np ε₀ V) kT
      (fun k hk ↦ (fciMinusEnergy0_triplet_lt hNp hNb hH hk).ne')
  let δ := min δ₀ (min δS δT); have hδ : 0 < δ := lt_min hδ₀ (lt_min hδS hδT)
  let Ψ₀ : ℝ → FermionFockSpace Nb := fun η ↦ fciPlusLift Np Nb (c₀ η)
  let Ψ_S : ℝ → FermionFockSpace Nb := fun η ↦ fciPlusLift Np Nb (c_S η)
  let Ψ_T : ℝ → FermionFockSpace Nb := fun η ↦ fciMinusLift Np Nb (c_T η)
  have hE₀_val : E₀ 0 = fciGroundEnergy0 (Np := Np) ε₀ := by
    rw [hE₀0, show k₀ = fciPlusGroundIdx (Nat.le_of_succ_le hNb) from rfl, fciPlusGroundIdx_def,
      fciPlusEnergy0_inl, Equiv.symm_apply_apply, gsConfig_def, fciGroundEnergy0_def]
  have hES_val : E_S 0 - E₀ 0 = fciFirstExcitationEnergy0 hNp hNb ε₀ := by
    rw [hES0, hE₀_val]; dsimp [kS]
    rw [fciPlusHLIdx_def, fciPlusEnergy0_inr, hlPairIdx_sum_energy hNp hNb ε₀]; ring
  have hET_val : E_T 0 - E₀ 0 = fciFirstExcitationEnergy0 hNp hNb ε₀ := by
    rw [hET0, hE₀_val]; dsimp [kT]
    rw [fciMinusHLIdx_def, fciMinusEnergy0_apply, hlPairIdx_sum_energy hNp hNb ε₀]; ring
  have hΨ₀0 : Ψ₀ 0 = fciGroundState0 (Nat.le_of_succ_le hNb) := by
    dsimp [Ψ₀]; rw [hc₀0, fciPlusLift_single]; exact fciPlusBasis_groundState0 _
  have hΨS0 : Ψ_S 0 = fciSinglet0 hNp hNb := by
    dsimp [Ψ_S]; rw [hcS0, fciPlusLift_single]; exact fciPlusBasis_singlet0 hNp hNb
  have hΨT0 : Ψ_T 0 = fciTriplet0 hNp hNb := by
    dsimp [Ψ_T]; rw [hcT0, fciMinusLift_single]; exact fciMinusBasis_triplet0 hNp hNb
  have hD0 := hDeriv₀ _ (hasDerivAt_fciPlusMatrix Np ε₀ V)
  have hDS := hDerivS _ (hasDerivAt_fciPlusMatrix Np ε₀ V)
  have hDT := hDerivT _ (hasDerivAt_fciMinusMatrix Np ε₀ V)
  simp only [Matrix.of_apply] at hD0 hDS hDT
  have hDS_val : (fockInner (fciPlusBasis Np Nb kS)
      (fockTwoBody V (fciPlusBasis Np Nb kS))).re -
      (fockInner (fciPlusBasis Np Nb k₀) (fockTwoBody V (fciPlusBasis Np Nb k₀))).re =
      fciSingletFirstOrder hNp hNb V := by
    rw [fciPlusBasis_groundState0 _, fciPlusBasis_singlet0 hNp hNb,
      fockInner_fciSinglet0_fockTwoBody hNp hNb V, add_comm, ← Complex.sub_re, add_sub_assoc,
      add_comm (V _ _ _ _ : ℂ), fockInner_fciExcitedAlpha0_fockTwoBody_sub_groundState0 hNp hNb V]
    simp [fciSingletFirstOrder_def, occBelow_pred_eq_erase hNp hNb]
  have hDT_val : (fockInner (fciMinusBasis Np Nb kT)
      (fockTwoBody V (fciMinusBasis Np Nb kT))).re -
      (fockInner (fciPlusBasis Np Nb k₀) (fockTwoBody V (fciPlusBasis Np Nb k₀))).re =
      fciTripletFirstOrder hNp hNb V := by
    rw [fciPlusBasis_groundState0 _, fciMinusBasis_triplet0 hNp hNb,
      fockInner_fciTriplet0_fockTwoBody hNp hNb V, ← Complex.sub_re, sub_right_comm,
      fockInner_fciExcitedAlpha0_fockTwoBody_sub_groundState0 hNp hNb V]
    simp [fciTripletFirstOrder_def, occBelow_pred_eq_erase hNp hNb]
  have hDeriv_S : HasDerivAt (fun η ↦ E_S η - E₀ η) (fciSingletFirstOrder hNp hNb V) 0 := by
    rw [← hDS_val]; exact hDS.fun_sub hD0
  have hDeriv_T : HasDerivAt (fun η ↦ E_T η - E₀ η) (fciTripletFirstOrder hNp hNb V) 0 := by
    rw [← hDT_val]; exact hDT.fun_sub hD0
  refine ⟨δ, hδ, E₀, E_S, E_T, c₀, c_S, c_T, Ψ₀, Ψ_S, Ψ_T,
    hE₀_ana.mono (Metric.ball_subset_ball (min_le_left _ _)),
    hES_ana.mono (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))),
    hET_ana.mono (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))),
    hc₀_ana.mono (Metric.ball_subset_ball (min_le_left _ _)),
    hcS_ana.mono (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))),
    hcT_ana.mono (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))),
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    hE₀_val, hES_val, hET_val, hΨ₀0, hΨS0, hΨT0,
    hΨ₀0 ▸ fockSpinSq_fciGroundState0 _, hΨS0 ▸ fockSpinSq_fciSinglet0 hNp hNb,
    hΨT0 ▸ fockSpinSq_fciTriplet0 hNp hNb, ?_, hDeriv_S, hDeriv_T, ?_⟩
  · intro η hη
    obtain ⟨hn0, he0⟩ := hEig₀ η (Metric.ball_subset_ball (min_le_left _ _) hη)
    obtain ⟨hnS, heS⟩ := hEigS η (Metric.ball_subset_ball
      ((min_le_right _ _).trans (min_le_left _ _)) hη)
    obtain ⟨hnT, heT⟩ := hEigT η (Metric.ball_subset_ball
      ((min_le_right _ _).trans (min_le_right _ _)) hη)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fockParity_fciPlusLift _ _ _, fockParity_fciPlusLift _ _ _,
      fockParity_fciMinusLift _ _ _⟩
    · dsimp [Ψ₀]; rw [fockInner_fciPlusLift, hn0]; norm_num
    · dsimp [Ψ_S]; rw [fockInner_fciPlusLift, hnS]; norm_num
    · dsimp [Ψ_T]; rw [fockInner_fciMinusLift, hnT]; norm_num
    · exact fockHamiltonian_fciPlusLift_of_eigenvector ε₀ V η (E₀ η : ℂ) (c₀ η) he0
    · exact fockHamiltonian_fciPlusLift_of_eigenvector ε₀ V η (E_S η : ℂ) (c_S η) heS
    · exact fockHamiltonian_fciMinusLift_of_eigenvector ε₀ V η (E_T η : ℂ) (c_T η) heT
  · intro hVpos
    let v0 := V ⟨Np - 1, by omega⟩ ⟨Np, hNb⟩ ⟨Np, hNb⟩ ⟨Np - 1, by omega⟩
    let g : ℝ → ℝ := fun η ↦ (E_S η - E₀ η) - (E_T η - E₀ η)
    have hg0 : g 0 = 0 := by dsimp [g]; rw [hES_val, hET_val, sub_self]
    have hg_deriv : HasDerivAt g (2 * v0) 0 := by
      rw [← fciSingletFirstOrder_sub_fciTripletFirstOrder hNp hNb V]
      exact hDeriv_S.fun_sub hDeriv_T
    have hev := (hasDerivAt_iff_tendsto.mp hg_deriv).eventually (eventually_lt_nhds (by linarith))
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhds_iff.mp hev
    refine ⟨min δ δ₁, lt_min hδ hδ₁, min_le_left _ _, fun η hη ↦ ?_⟩
    have hmem : η ∈ Metric.ball (0 : ℝ) δ₁ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη.1]
      exact lt_of_lt_of_le hη.2 (min_le_right _ _)
    have hlt : η⁻¹ * |g η - η * (2 * v0)| < v0 := by
      simpa [v0, sub_zero, hg0, abs_of_pos hη.1] using hball hmem
    have hmul := mul_lt_mul_of_pos_left hlt hη.1
    rw [← mul_assoc, mul_inv_cancel₀ hη.1.ne', one_mul] at hmul
    have hvpos' : 0 < η * v0 := mul_pos hη.1 hVpos
    have hpos_g : 0 < g η := by linarith [(abs_lt.mp hmul).1]
    dsimp [g] at hpos_g; linarith

/-! ### 2. General-`h` Orbital Basis Lift and H4 Overlap Identity -/

private def orbitalLin {Nb : ℕ} (Φ : Matrix (Fin Nb) (Fin Nb) ℝ) :
    (SpinOrbital Nb → ℂ) →ₗ[ℂ] (SpinOrbital Nb → ℂ) :=
  (spinOrbitalBasis Nb).constr ℂ fun p ↦
    ∑ κ : Fin Nb, (Φ κ (ofLex p).1 : ℂ) • spinOrbitalBasis Nb (toLex (κ, (ofLex p).2))

theorem fockOrbitalTransform_comp {Nb : ℕ} (A B : Matrix (Fin Nb) (Fin Nb) ℝ) :
    fockOrbitalTransform A ∘ₗ fockOrbitalTransform B = fockOrbitalTransform (A * B) := by
  have hc : (orbitalLin A).comp (orbitalLin B) = orbitalLin (A * B) := by
    apply (spinOrbitalBasis Nb).ext; intro p; obtain ⟨⟨k, σ⟩, rfl⟩ := toLex.surjective p
    simp only [orbitalLin, LinearMap.comp_apply, Module.Basis.constr_basis, ofLex_toLex, map_sum,
      map_smul, Finset.smul_sum, smul_smul, Matrix.mul_apply, Complex.ofReal_sum,
      Complex.ofReal_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun q _ ↦ by rw [mul_comm (A r q : ℂ)]
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.comp_apply, fockOrbitalTransform_def, fockOrbitalTransform_def,
    fockOrbitalTransform_def]
  change (ExteriorAlgebra.map (orbitalLin A)) ((ExteriorAlgebra.map (orbitalLin B)) x) =
    ExteriorAlgebra.map (orbitalLin (A * B)) x
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hc]

theorem fockOrbitalTransform_one {Nb : ℕ} :
    (fockOrbitalTransform (1 : Matrix (Fin Nb) (Fin Nb) ℝ)) = LinearMap.id := by
  have h1 : orbitalLin (1 : Matrix (Fin Nb) (Fin Nb) ℝ) = LinearMap.id := by
    apply (spinOrbitalBasis Nb).ext; intro p; obtain ⟨⟨k, σ⟩, rfl⟩ := toLex.surjective p
    simp only [orbitalLin, Module.Basis.constr_basis, ofLex_toLex, LinearMap.id_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single k (fun _ _ hκ ↦ by simp [hκ]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  refine LinearMap.ext fun x ↦ ?_; rw [fockOrbitalTransform_def, LinearMap.id_apply]
  change ExteriorAlgebra.map (orbitalLin 1) x = x
  rw [h1, ExteriorAlgebra.map_id, AlgHom.id_apply]

theorem fockOrbitalTransform_comm_fockSpinSwap {Nb : ℕ} (Φ : Matrix (Fin Nb) (Fin Nb) ℝ) :
    fockOrbitalTransform Φ ∘ₗ fockSpinSwap = fockSpinSwap ∘ₗ fockOrbitalTransform Φ := by
  let swapLin : (SpinOrbital Nb → ℂ) →ₗ[ℂ] (SpinOrbital Nb → ℂ) :=
    (spinOrbitalBasis Nb).constr ℂ fun p ↦
      spinOrbitalBasis Nb (toLex ((ofLex p).1, !(ofLex p).2))
  have hc : (orbitalLin Φ).comp swapLin = swapLin.comp (orbitalLin Φ) := by
    apply (spinOrbitalBasis Nb).ext; intro p
    obtain ⟨⟨k, σ⟩, rfl⟩ := toLex.surjective p; simp [orbitalLin, swapLin]
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, fockOrbitalTransform_def, fockSpinSwap_def]
  change (ExteriorAlgebra.map (orbitalLin Φ)) ((ExteriorAlgebra.map swapLin) x) =
    (ExteriorAlgebra.map swapLin) ((ExteriorAlgebra.map (orbitalLin Φ)) x)
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    ExteriorAlgebra.map_comp_map, hc]

theorem fockOrbitalTransform_comm_fockParity (Np : ℕ) {Nb : ℕ}
    (Φ : Matrix (Fin Nb) (Fin Nb) ℝ) :
    fockOrbitalTransform Φ ∘ₗ fockParity Np = fockParity Np ∘ₗ fockOrbitalTransform Φ := by
  rw [fockParity_def, LinearMap.comp_smul, LinearMap.smul_comp,
    fockOrbitalTransform_comm_fockSpinSwap]

theorem fockInner_fockOrbitalTransform {Nb : ℕ} (Φ : Matrix (Fin Nb) (Fin Nb) ℝ)
    (hOrth : Φ * Φᵀ = 1) (x y : FermionFockSpace Nb) :
    fockInner (fockOrbitalTransform Φ x) (fockOrbitalTransform Φ y) = fockInner x y := by
  let A : SpinOrbital Nb → SpinOrbital Nb → ℂ :=
    fun q p ↦ if (ofLex q).2 = (ofLex p).2 then (Φ (ofLex q).1 (ofLex p).1 : ℂ) else 0
  have hU : ∀ p, orbitalLin Φ (spinOrbitalBasis Nb p) = ∑ q, A q p • spinOrbitalBasis Nb q :=
    fun p ↦ by
      obtain ⟨⟨kp, σp⟩, rfl⟩ := toLex.surjective p
      simp only [orbitalLin, Module.Basis.constr_basis, ofLex_toLex, A]
      rw [← Equiv.sum_comp toLex, Fintype.sum_prod_type, Finset.sum_comm]
      rw [Fintype.sum_eq_single σp (fun τ hτ ↦ by simp [hτ])]; simp
  have hV : ∀ q, orbitalLin Φᵀ (spinOrbitalBasis Nb q) =
      ∑ p, starRingEnd ℂ (A q p) • spinOrbitalBasis Nb p := fun q ↦ by
    obtain ⟨⟨kq, σq⟩, rfl⟩ := toLex.surjective q
    simp only [orbitalLin, Module.Basis.constr_basis, ofLex_toLex, A, Matrix.transpose_apply]
    rw [← Equiv.sum_comp toLex, Fintype.sum_prod_type, Finset.sum_comm]
    rw [Fintype.sum_eq_single σq (fun τ hτ ↦ by simp [hτ.symm])]; simp
  have hadj : ∀ a b, fockInner (fockOrbitalTransform Φ a) b =
      fockInner a (fockOrbitalTransform Φᵀ b) := fun a b ↦ by
    rw [fockOrbitalTransform_def, fockOrbitalTransform_def]
    exact fockInner_exteriorAlgebra_map_adjoint (orbitalLin Φ) (orbitalLin Φᵀ) A hU hV a b
  have hinv : fockOrbitalTransform Φᵀ (fockOrbitalTransform Φ y) = y := by
    rw [← LinearMap.comp_apply, fockOrbitalTransform_comp, mul_eq_one_comm.mp hOrth,
      fockOrbitalTransform_one, LinearMap.id_apply]
  rw [hadj, hinv]

/-- General-`h` version of `exists_analytic_fci_excitation_branches`: for any Hermitian `h`
diagonalized by `Φ ∈ O(Nb)` with nondegenerate eigenvalues `ε₀` satisfying `(H)`, the FCI
eigenstates of `fockGeneralHamiltonian h V η` lift from the `ε₀`-MO basis via
`fockOrbitalTransform Φ`. -/
theorem exists_analytic_fci_excitation_branches_general {Np Nb : ℕ} (hNp : 1 ≤ Np)
    (hNb : Np + 1 ≤ Nb) (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb)
    (Φ : Matrix (Fin Nb) (Fin Nb) ℝ) (ε₀ : Fin Nb → ℝ) (hOrth : Φ * Φᵀ = 1)
    (hDiag : (Φᵀ.map Complex.ofReal) * h * (Φ.map Complex.ofReal) =
      Matrix.diagonal fun p ↦ (ε₀ p : ℂ))
    (hH : HasNonDegenerateOrbitalSums Np Nb ε₀) :
    ∃ δ > 0, ∃ E₀ E_S E_T : ℝ → ℝ,
      ∃ c₀ c_S : ℝ → EuclideanSpace ℂ (Fin (fciPlusDim Np Nb)),
      ∃ c_T : ℝ → EuclideanSpace ℂ (Fin (fciMinusDim Np Nb)),
      ∃ Ψ₀ Ψ_S Ψ_T : ℝ → FermionFockSpace Nb,
        AnalyticOnNhd ℝ E₀ (Metric.ball 0 δ) ∧ AnalyticOnNhd ℝ E_S (Metric.ball 0 δ) ∧
        AnalyticOnNhd ℝ E_T (Metric.ball 0 δ) ∧ AnalyticOnNhd ℝ c₀ (Metric.ball 0 δ) ∧
        AnalyticOnNhd ℝ c_S (Metric.ball 0 δ) ∧ AnalyticOnNhd ℝ c_T (Metric.ball 0 δ) ∧
        (∀ η, Ψ₀ η = fockOrbitalTransform Φ (fciPlusLift Np Nb (c₀ η))) ∧
        (∀ η, Ψ_S η = fockOrbitalTransform Φ (fciPlusLift Np Nb (c_S η))) ∧
        (∀ η, Ψ_T η = fockOrbitalTransform Φ (fciMinusLift Np Nb (c_T η))) ∧
        E₀ 0 = fciGroundEnergy0 (Np := Np) ε₀ ∧
        E_S 0 - E₀ 0 = fciFirstExcitationEnergy0 hNp hNb ε₀ ∧
        E_T 0 - E₀ 0 = fciFirstExcitationEnergy0 hNp hNb ε₀ ∧
        Ψ₀ 0 = fockOrbitalTransform Φ (fciGroundState0 (Nat.le_of_succ_le hNb)) ∧
        Ψ_S 0 = fockOrbitalTransform Φ (fciSinglet0 hNp hNb) ∧
        Ψ_T 0 = fockOrbitalTransform Φ (fciTriplet0 hNp hNb) ∧
        (∀ η ∈ Metric.ball 0 δ,
          fockInner (Ψ₀ η) (Ψ₀ η) = 1 ∧
          fockInner (Ψ_S η) (Ψ_S η) = 1 ∧
          fockInner (Ψ_T η) (Ψ_T η) = 1 ∧
          fockGeneralHamiltonian h V η (Ψ₀ η) = (E₀ η : ℂ) • Ψ₀ η ∧
          fockGeneralHamiltonian h V η (Ψ_S η) = (E_S η : ℂ) • Ψ_S η ∧
          fockGeneralHamiltonian h V η (Ψ_T η) = (E_T η : ℂ) • Ψ_T η ∧
          fockParity Np (Ψ₀ η) = Ψ₀ η ∧
          fockParity Np (Ψ_S η) = Ψ_S η ∧
          fockParity Np (Ψ_T η) = -Ψ_T η) ∧
        HasDerivAt (fun η ↦ E_S η - E₀ η) (fciSingletFirstOrder hNp hNb (V.transform Φ)) 0 ∧
        HasDerivAt (fun η ↦ E_T η - E₀ η) (fciTripletFirstOrder hNp hNb (V.transform Φ)) 0 ∧
        (0 < (V.transform Φ) ⟨Np - 1, by omega⟩ ⟨Np, hNb⟩ ⟨Np, hNb⟩ ⟨Np - 1, by omega⟩ →
          ∃ δ' > 0, δ' ≤ δ ∧ ∀ η ∈ Set.Ioo 0 δ', E_T η - E₀ η < E_S η - E₀ η) := by
  obtain ⟨δ, hδ, E₀, E_S, E_T, c₀, c_S, c_T, Ψ₀', Ψ_S', Ψ_T',
    hE₀_ana, hES_ana, hET_ana, hc₀_ana, hcS_ana, hcT_ana, hΨ₀', hΨS', hΨT',
    hE₀0, hES0, hET0, hΨ₀0, hΨS0, hΨT0, _, _, _, hBall, hDS, hDT, hStrict⟩ :=
    exists_analytic_fci_excitation_branches hNp hNb ε₀ hH (V.transform Φ)
  let Ψ₀ : ℝ → FermionFockSpace Nb := fun η ↦ fockOrbitalTransform Φ (Ψ₀' η)
  let Ψ_S : ℝ → FermionFockSpace Nb := fun η ↦ fockOrbitalTransform Φ (Ψ_S' η)
  let Ψ_T : ℝ → FermionFockSpace Nb := fun η ↦ fockOrbitalTransform Φ (Ψ_T' η)
  refine ⟨δ, hδ, E₀, E_S, E_T, c₀, c_S, c_T, Ψ₀, Ψ_S, Ψ_T,
    hE₀_ana, hES_ana, hET_ana, hc₀_ana, hcS_ana, hcT_ana,
    fun η ↦ by simp [Ψ₀, hΨ₀'], fun η ↦ by simp [Ψ_S, hΨS'], fun η ↦ by simp [Ψ_T, hΨT'],
    hE₀0, hES0, hET0, by simp [Ψ₀, hΨ₀0], by simp [Ψ_S, hΨS0], by simp [Ψ_T, hΨT0], ?_,
    hDS, hDT, hStrict⟩
  intro η hη
  obtain ⟨hn0, hnS, hnT, he0, heS, heT, hp0, hpS, hpT⟩ := hBall η hη
  have hcomm := fun x ↦ LinearMap.congr_fun
    (fockGeneralHamiltonian_comp_orbitalTransform h V Φ ε₀ η hOrth hDiag) x
  have hpcomm := fun x ↦ LinearMap.congr_fun (fockOrbitalTransform_comm_fockParity Np Φ) x
  refine ⟨(fockInner_fockOrbitalTransform Φ hOrth _ _).trans hn0,
    (fockInner_fockOrbitalTransform Φ hOrth _ _).trans hnS,
    (fockInner_fockOrbitalTransform Φ hOrth _ _).trans hnT,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [Ψ₀]; rw [← LinearMap.comp_apply, hcomm, LinearMap.comp_apply, he0, map_smul,
      Complex.coe_smul]
  · dsimp [Ψ_S]; rw [← LinearMap.comp_apply, hcomm, LinearMap.comp_apply, heS, map_smul,
      Complex.coe_smul]
  · dsimp [Ψ_T]; rw [← LinearMap.comp_apply, hcomm, LinearMap.comp_apply, heT, map_smul,
      Complex.coe_smul]
  · dsimp [Ψ₀]; rw [← LinearMap.comp_apply, ← hpcomm, LinearMap.comp_apply, hp0]
  · dsimp [Ψ_S]; rw [← LinearMap.comp_apply, ← hpcomm, LinearMap.comp_apply, hpS]
  · dsimp [Ψ_T]; rw [← LinearMap.comp_apply, ← hpcomm, LinearMap.comp_apply, hpT, map_neg]

/-- Dimension of the `S_z = 0` FCI space for H4 in a minimal basis (`Np = 2, Nb = 4`):
`\binom{4}{2}^2 = 36` (`LR_Kahler_v2.tex` line 936). -/
theorem card_szZeroConfig_H4 : Fintype.card (SzZeroConfig 2 4) = 36 := by
  rw [card_szZeroConfig]; decide

/-- H4 CP2/FCI superposition identity (`LR_Kahler_v2.tex` line 982):
`\Phi_\alpha^{(0)} = \frac{1}{\sqrt{2}}(\Psi_S^{(0)} + \Psi_T^{(0)})`. -/
theorem fciExcitedAlpha0_eq_singlet_add_triplet {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    fciExcitedAlpha0 hNp hNb =
      (1 / Real.sqrt 2 : ℂ) • (fciSinglet0 hNp hNb + fciTriplet0 hNp hNb) := by
  rw [fciSinglet0_def, fciTriplet0_def, ← smul_add, add_add_sub_cancel, ← two_smul ℂ,
    smul_smul, smul_smul, inv_sqrt_two_sq_mul_two, one_smul]

/-- Companion identity `\Phi_\beta^{(0)} = \frac{1}{\sqrt{2}}(\Psi_S^{(0)} - \Psi_T^{(0)})`. -/
theorem fciExcitedBeta0_eq_singlet_sub_triplet {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    fciExcitedBeta0 hNp hNb =
      (1 / Real.sqrt 2 : ℂ) • (fciSinglet0 hNp hNb - fciTriplet0 hNp hNb) := by
  rw [fciSinglet0_def, fciTriplet0_def, ← smul_sub, add_sub_sub_cancel, ← two_smul ℂ,
    smul_smul, smul_smul, inv_sqrt_two_sq_mul_two, one_smul]

theorem fockInner_fciSinglet0_fciExcitedAlpha0 {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    fockInner (fciSinglet0 hNp hNb) (fciExcitedAlpha0 hNp hNb) = (1 / Real.sqrt 2 : ℂ) := by
  rw [fciExcitedAlpha0_eq_singlet_add_triplet hNp hNb, fockInner_smul_right, fockInner_add_right,
    fockInner_fciSinglet0_self, fockInner_fciSinglet0_fciTriplet0, add_zero, mul_one]

theorem fockInner_fciTriplet0_fciExcitedAlpha0 {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    fockInner (fciTriplet0 hNp hNb) (fciExcitedAlpha0 hNp hNb) = (1 / Real.sqrt 2 : ℂ) := by
  rw [fciExcitedAlpha0_eq_singlet_add_triplet hNp hNb, fockInner_smul_right, fockInner_add_right,
    ← fockInner_conj_symm, fockInner_fciSinglet0_fciTriplet0, map_zero, zero_add,
    fockInner_fciTriplet0_self, mul_one]

theorem fockInner_fciSinglet0_fciExcitedBeta0 {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    fockInner (fciSinglet0 hNp hNb) (fciExcitedBeta0 hNp hNb) = (1 / Real.sqrt 2 : ℂ) := by
  rw [fciExcitedBeta0_eq_singlet_sub_triplet hNp hNb, fockInner_smul_right, fockInner_sub_right,
    fockInner_fciSinglet0_self, fockInner_fciSinglet0_fciTriplet0, sub_zero, mul_one]

theorem fockInner_fciTriplet0_fciExcitedBeta0 {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb) :
    fockInner (fciTriplet0 hNp hNb) (fciExcitedBeta0 hNp hNb) = -(1 / Real.sqrt 2 : ℂ) := by
  rw [fciExcitedBeta0_eq_singlet_sub_triplet hNp hNb, fockInner_smul_right, fockInner_sub_right,
    ← fockInner_conj_symm, fockInner_fciSinglet0_fciTriplet0, map_zero, zero_sub,
    fockInner_fciTriplet0_self, mul_neg, mul_one]

/-- Squared overlap weights `|c_S|^2 = |c_T|^2 = 1/2` of `\Phi_\alpha^{(0)}` and
`\Phi_\beta^{(0)}` onto the singlet and triplet FCI states (`LR_Kahler_v2.tex` line 982). -/
theorem normSq_fockInner_singlet_triplet_excitedAlpha_beta {Np Nb : ℕ} (hNp : 1 ≤ Np)
    (hNb : Np + 1 ≤ Nb) :
    Complex.normSq (fockInner (fciSinglet0 hNp hNb) (fciExcitedAlpha0 hNp hNb)) = 1 / 2 ∧
    Complex.normSq (fockInner (fciTriplet0 hNp hNb) (fciExcitedAlpha0 hNp hNb)) = 1 / 2 ∧
    Complex.normSq (fockInner (fciSinglet0 hNp hNb) (fciExcitedBeta0 hNp hNb)) = 1 / 2 ∧
    Complex.normSq (fockInner (fciTriplet0 hNp hNb) (fciExcitedBeta0 hNp hNb)) = 1 / 2 := by
  have hns : Complex.normSq (1 / Real.sqrt 2 : ℂ) = 1 / 2 := by
    have hc : (1 / Real.sqrt 2 : ℂ) = (((1 / Real.sqrt 2 : ℝ) : ℂ)) := by push_cast; rfl
    rw [hc, Complex.normSq_ofReal, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  rw [fockInner_fciSinglet0_fciExcitedAlpha0, fockInner_fciTriplet0_fciExcitedAlpha0,
    fockInner_fciSinglet0_fciExcitedBeta0, fockInner_fciTriplet0_fciExcitedBeta0,
    Complex.normSq_neg]
  exact ⟨hns, hns, hns, hns⟩

end Papers.arxiv_2506_16420
