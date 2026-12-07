module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Szalay, "The three kinds of
   three-qubit entanglement", arXiv:2511.07617 (v3), https://arxiv.org/abs/2511.07617v3, DOI:
   https://doi.org/10.22331/q-2026-10-22-2242. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07617.Defs

import Papers.arxiv_2511_07617.SingleQubitSVD

/-!
# Two-Outcome Kraus Reduction and Pure LOCC Monotonicity

Reduces pure-state LOCC entanglement monotonicity to two-outcome single-qubit operations, proves
that increasing concave transformations preserve pure entanglement monotonicity, and derives the
product-Kraus inequality.

## Main declarations

- `Papers.arxiv_2511_07617.IsTwoOutcomeSinglePartyMonotone`,
  `Papers.arxiv_2511_07617.isTwoOutcomeSinglePartyMonotone_iff`: two-outcome single-party
  LOCC monotonicity.
- `Papers.arxiv_2511_07617.isNormalizedState_singlePartyOutcome`,
  `Papers.arxiv_2511_07617.sum_singlePartyProb_eq_one`: normalization and probability sum for
  single-qubit Kraus operations.
- `Papers.arxiv_2511_07617.isSinglePartyMonotone_of_twoOutcome`,
  `Papers.arxiv_2511_07617.isEntanglementMonotone_of_singleParty`,
  `Papers.arxiv_2511_07617.isEntanglementMonotone_of_twoOutcome`: reduction of general
  $m$-outcome pure LOCC protocols to two-outcome single-qubit operations.
- `Papers.arxiv_2511_07617.isEntanglementMonotone_comp_on`,
  `Papers.arxiv_2511_07617.isEntanglementMonotone_comp`,
  `Papers.arxiv_2511_07617.productKraus_expectedValue_le_of_isEntanglementMonotone`:
  increasing concave composition and product-Kraus bridge.

## Source correspondence

Corresponds to `3qbW.tex` (`arXiv:2511.07617v3`):
- Section 3 (lines 617--618): increasing concave functions of entanglement monotones.
- Appendix A.1 (`\label{sec:Proofs.i}`, lines 921--945): `\eqref{eq:pureentmon}` and two-outcome
  single-qubit reduction.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2511_07617

/-- Two-outcome single-party LOCC monotonicity: `f` is nonincreasing on average under every
two-outcome Kraus measurement on any single qubit `a`. -/
def IsTwoOutcomeSinglePartyMonotone (f : ThreeQubitVec → ℝ) : Prop :=
  ∀ (ψ : ThreeQubitVec), QuantumInformation.IsNormalizedState ψ →
    ∀ (a : Fin 3) (M : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
      IsSinglePartyKraus M →
        (∑ μ : Fin 2,
          if singlePartyProb a (M μ) ψ = 0 then 0
          else singlePartyProb a (M μ) ψ * f (singlePartyOutcome a (M μ) ψ)) ≤ f ψ

lemma isTwoOutcomeSinglePartyMonotone_iff (f : ThreeQubitVec → ℝ) :
    IsTwoOutcomeSinglePartyMonotone f ↔
      ∀ (ψ : ThreeQubitVec), QuantumInformation.IsNormalizedState ψ →
        ∀ (a : Fin 3) (M : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
          IsSinglePartyKraus M →
            (∑ μ : Fin 2,
              if singlePartyProb a (M μ) ψ = 0 then 0
              else singlePartyProb a (M μ) ψ * f (singlePartyOutcome a (M μ) ψ)) ≤ f ψ := by
  rfl

private lemma localAction_zero_right (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    localAction A 0 = 0 := by
  simp [localAction_def]

private lemma localAction_smul (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ)
    (ψ : ThreeQubitVec) : localAction A (c • ψ) = c • localAction A ψ := by
  ext σ
  simp only [localAction_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun τ _ ↦ by ring

private lemma localAction_mul (A B : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (ψ : ThreeQubitVec) :
    localAction A (localAction B ψ) = localAction (fun a ↦ A a * B a) ψ := by
  rw [localAction_def, localAction_def, localAction_def, WithLp.ofLp_toLp,
    Matrix.mulVec_mulVec, Matrix.piIsometry_mul]

private lemma singleLocalOp_mul (a : Fin 3) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (fun b ↦ singleLocalOp a A b * singleLocalOp a B b) = singleLocalOp a (A * B) := by
  funext b
  by_cases h : b = a <;> simp [h]

private lemma localAction_singleLocalOp_mul (a : Fin 3) (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (ψ : ThreeQubitVec) :
    localAction (singleLocalOp a A) (localAction (singleLocalOp a B) ψ) =
      localAction (singleLocalOp a (A * B)) ψ := by
  rw [localAction_mul, singleLocalOp_mul]

private lemma singlePartyProb_nonneg (a : Fin 3) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (ψ : ThreeQubitVec) : 0 ≤ singlePartyProb a M ψ := by
  rw [singlePartyProb_def]
  exact sq_nonneg _

private lemma singlePartyProb_zero (a : Fin 3) (ψ : ThreeQubitVec) :
    singlePartyProb a 0 ψ = 0 := by
  have hloc : localAction (singleLocalOp a 0) ψ = 0 := by
    ext σ
    simp only [localAction_apply, PiLp.zero_apply]
    refine Finset.sum_eq_zero fun τ _ ↦ ?_
    have hprod : ∏ b : Fin 3, singleLocalOp a 0 b (σ b) (τ b) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
    simp [hprod]
  rw [singlePartyProb_def, hloc, norm_zero, zero_pow two_ne_zero]

/-- Any nonzero-probability single-qubit Kraus outcome state is normalized. -/
theorem isNormalizedState_singlePartyOutcome {a : Fin 3} {M : Matrix (Fin 2) (Fin 2) ℂ}
    {ψ : ThreeQubitVec} (hp : singlePartyProb a M ψ ≠ 0) :
    QuantumInformation.IsNormalizedState (singlePartyOutcome a M ψ) := by
  rw [singlePartyProb_def] at hp
  rw [QuantumInformation.isNormalizedState_iff, singlePartyOutcome_def]
  set φ := localAction (singleLocalOp a M) ψ
  have hφ : ‖φ‖ ≠ 0 := fun h ↦ hp (by simp [h])
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg φ),
    inv_mul_cancel₀ hφ]

private lemma piIsometry_singleLocalOp_eq_subsystemLift (a : Fin 3)
    (B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.piIsometry (singleLocalOp a B) =
      Matrix.subsystemLift (α := fun _ : Fin 3 ↦ Fin 2) a B := by
  ext σ τ
  rw [Matrix.piIsometry_apply, Matrix.subsystemLift_apply]
  split_ifs with h
  · rw [Fintype.prod_eq_single a (fun b hb ↦ by simp [singleLocalOp_ne hb, h b hb]),
      singleLocalOp_self]
  · push Not at h
    obtain ⟨b, hba, hne⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp [singleLocalOp_ne hba, hne])

private lemma star_mul_self_complex (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm]
  simpa [Complex.star_def, Complex.ofReal_pow] using Complex.mul_conj' z

private lemma norm_sq_localAction (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (ψ : ThreeQubitVec) :
    ((‖localAction A ψ‖ ^ 2 : ℝ) : ℂ) =
      star ψ.ofLp ⬝ᵥ (((Matrix.piIsometry A)ᴴ * Matrix.piIsometry A) *ᵥ ψ.ofLp) := by
  rw [localAction_def, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
  calc
    ∑ i : Fin 3 → Fin 2, ((‖(WithLp.toLp 2 (Matrix.piIsometry A *ᵥ ψ.ofLp)) i‖ ^ 2 : ℝ) : ℂ)
        = ∑ i : Fin 3 → Fin 2,
            star ((Matrix.piIsometry A *ᵥ ψ.ofLp) i) * ((Matrix.piIsometry A *ᵥ ψ.ofLp) i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PiLp.toLp_apply, ← star_mul_self_complex]
    _ = star (Matrix.piIsometry A *ᵥ ψ.ofLp) ⬝ᵥ (Matrix.piIsometry A *ᵥ ψ.ofLp) := rfl
    _ = star ψ.ofLp ⬝ᵥ (((Matrix.piIsometry A)ᴴ * Matrix.piIsometry A) *ᵥ ψ.ofLp) := by
      rw [← star_star ψ.ofLp, ← Matrix.vecMul_conjTranspose (Matrix.piIsometry A) (star ψ.ofLp),
        star_star, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

/-- Outcome probabilities of any complete single-qubit Kraus family sum to `1` on every
normalized three-qubit state vector. -/
theorem sum_singlePartyProb_eq_one {a : Fin 3} {m : ℕ}
    {M : Fin m → Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSinglePartyKraus M)
    {ψ : ThreeQubitVec} (hψ : QuantumInformation.IsNormalizedState ψ) :
    ∑ μ : Fin m, singlePartyProb a (M μ) ψ = 1 := by
  rw [isSinglePartyKraus_iff] at hM
  rw [QuantumInformation.isNormalizedState_iff] at hψ
  have hsum_lift :
      (∑ μ : Fin m, (Matrix.piIsometry (singleLocalOp a (M μ)))ᴴ *
        Matrix.piIsometry (singleLocalOp a (M μ))) = 1 := by
    have hterm (μ : Fin m) :
        (Matrix.piIsometry (singleLocalOp a (M μ)))ᴴ *
            Matrix.piIsometry (singleLocalOp a (M μ)) =
          Matrix.subsystemLift (α := fun _ : Fin 3 ↦ Fin 2) a ((M μ)ᴴ * M μ) := by
      rw [piIsometry_singleLocalOp_eq_subsystemLift, ← Matrix.subsystemLift_conjTranspose,
        ← Matrix.subsystemLift_mul]
    simp_rw [hterm]
    have hadd :
        (∑ μ : Fin m, Matrix.subsystemLift (α := fun _ : Fin 3 ↦ Fin 2) a ((M μ)ᴴ * M μ)) =
          Matrix.subsystemLift (α := fun _ : Fin 3 ↦ Fin 2) a (∑ μ : Fin m, (M μ)ᴴ * M μ) := by
      ext σ τ
      simp only [Matrix.sum_apply, Matrix.subsystemLift_apply]
      split_ifs <;> simp
    rw [hadd, hM, Matrix.subsystemLift_one]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one]
  calc
    ∑ μ : Fin m, ((singlePartyProb a (M μ) ψ : ℝ) : ℂ)
        = ∑ μ : Fin m, star ψ.ofLp ⬝ᵥ
            (((Matrix.piIsometry (singleLocalOp a (M μ)))ᴴ *
              Matrix.piIsometry (singleLocalOp a (M μ))) *ᵥ ψ.ofLp) := by
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [singlePartyProb_def, norm_sq_localAction]
    _ = star ψ.ofLp ⬝ᵥ
          ((∑ μ : Fin m, (Matrix.piIsometry (singleLocalOp a (M μ)))ᴴ *
            Matrix.piIsometry (singleLocalOp a (M μ))) *ᵥ ψ.ofLp) := by
      simp_rw [Matrix.sum_mulVec, dotProduct_sum]
    _ = star ψ.ofLp ⬝ᵥ ψ.ofLp := by rw [hsum_lift, Matrix.one_mulVec]
    _ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun σ _ ↦ star_mul_self_complex (ψ.ofLp σ)
    _ = 1 := by rw [hψ, one_pow, Complex.ofReal_one]

private lemma sum_conjTranspose_mul_self_posSemidef {ι : Type*}
    (s : Finset ι) (K : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    (∑ μ ∈ s, (K μ)ᴴ * K μ).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert μ s hμ ih =>
    rw [Finset.sum_insert hμ]
    exact (Matrix.posSemidef_conjTranspose_mul_self (K μ)).add ih

private lemma spectral_diag_of_isHermitian (H : Matrix (Fin 2) (Fin 2) ℂ)
    (hH : H.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * H *
        (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) := by
  set V := hH.eigenvectorUnitary
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hV1 : (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (V : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self V
  have hV2 : star (V : Matrix (Fin 2) (Fin 2) ℂ) * (V : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    Unitary.coe_star_mul_self V
  calc
    (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * H * (V : Matrix (Fin 2) (Fin 2) ℂ)
        = ((V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (V : Matrix (Fin 2) (Fin 2) ℂ)) *
            Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
            (star (V : Matrix (Fin 2) (Fin 2) ℂ) * (V : Matrix (Fin 2) (Fin 2) ℂ)) := by
      conv_lhs => rw [hspec]
      simp only [V, Matrix.mul_assoc]
    _ = Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) := by
      rw [hV1, hV2, Matrix.one_mul, Matrix.mul_one]
      rfl

private lemma exists_posSemidef_sqrt_diag (S : Matrix (Fin 2) (Fin 2) ℂ) (hS : S.PosSemidef) :
    ∃ (V : Matrix.unitaryGroup (Fin 2) ℂ) (d : Fin 2 → ℝ) (R : Matrix (Fin 2) (Fin 2) ℂ),
      (∀ i, 0 ≤ d i) ∧
      (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * S * (V : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal (fun i ↦ (d i : ℂ)) ∧
      Rᴴ * R = S ∧
      R = (V : Matrix (Fin 2) (Fin 2) ℂ) *
        Matrix.diagonal (fun i ↦ (Real.sqrt (d i) : ℂ)) *
        (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
  let V := hS.isHermitian.eigenvectorUnitary
  let d := hS.isHermitian.eigenvalues
  let Dsqrt : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun i ↦ (Real.sqrt (d i) : ℂ))
  let R : Matrix (Fin 2) (Fin 2) ℂ :=
    (V : Matrix (Fin 2) (Fin 2) ℂ) * Dsqrt * (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ
  have hV1 : (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (V : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self V
  have hDsqrt_herm : Dsqrtᴴ = Dsqrt := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Dsqrt]
  have hR_herm : Rᴴ = R := by
    simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hDsqrt_herm,
      Matrix.mul_assoc]
  have hd : ∀ i, 0 ≤ d i := hS.eigenvalues_nonneg
  have hDsqrt_sq : Dsqrt * Dsqrt = Matrix.diagonal (RCLike.ofReal ∘ d) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Dsqrt, ← Complex.ofReal_mul, Real.mul_self_sqrt (hd _)]
  refine ⟨V, d, R, hd, spectral_diag_of_isHermitian S hS.isHermitian, ?_, rfl⟩
  calc
    Rᴴ * R = R * R := by rw [hR_herm]
    _ = (V : Matrix (Fin 2) (Fin 2) ℂ) * Dsqrt *
          ((V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (V : Matrix (Fin 2) (Fin 2) ℂ)) * Dsqrt *
          (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by simp only [R, Matrix.mul_assoc]
    _ = (V : Matrix (Fin 2) (Fin 2) ℂ) * (Dsqrt * Dsqrt) * (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
      rw [hV1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = S := by
      have hspec := hS.isHermitian.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hspec
      rw [hDsqrt_sq]
      simpa [V, d, Matrix.star_eq_conjTranspose] using hspec.symm

private lemma exists_kraus_split_two_outcome {k : ℕ}
    {M : Fin (k + 2) → Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSinglePartyKraus M) :
    ∃ R : Matrix (Fin 2) (Fin 2) ℂ, ∃ N : Fin (k + 1) → Matrix (Fin 2) (Fin 2) ℂ,
      IsSinglePartyKraus ![M 0, R] ∧ IsSinglePartyKraus N ∧
        ∀ μ : Fin (k + 1), M μ.succ = N μ * R := by
  rw [isSinglePartyKraus_iff, Fin.sum_univ_succ] at hM
  have hS_psd :=
    sum_conjTranspose_mul_self_posSemidef (Finset.univ : Finset (Fin (k + 1))) (fun μ ↦ M μ.succ)
  obtain ⟨V, d, R, hd, hSdiag, hR_sq, hR_eq⟩ := exists_posSemidef_sqrt_diag _ hS_psd
  have hV1 : (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (V : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self V
  have hV2 : (V : Matrix (Fin 2) (Fin 2) ℂ) * (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self V
  have hMR : IsSinglePartyKraus ![M 0, R] := by
    rw [isSinglePartyKraus_iff, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hR_sq]
    exact hM
  have hB : ∑ μ : Fin (k + 1),
      (M μ.succ * (V : Matrix (Fin 2) (Fin 2) ℂ))ᴴ *
        (M μ.succ * (V : Matrix (Fin 2) (Fin 2) ℂ)) =
      Matrix.diagonal (fun i ↦ (d i : ℂ)) := by
    calc
      ∑ μ : Fin (k + 1),
          (M μ.succ * (V : Matrix (Fin 2) (Fin 2) ℂ))ᴴ *
            (M μ.succ * (V : Matrix (Fin 2) (Fin 2) ℂ))
          = (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
              (∑ μ ∈ (Finset.univ : Finset (Fin (k + 1))), (M μ.succ)ᴴ * M μ.succ) *
              (V : Matrix (Fin 2) (Fin 2) ℂ) := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, Finset.mul_sum, Finset.sum_mul]
      _ = Matrix.diagonal (fun i ↦ (d i : ℂ)) := hSdiag
  obtain ⟨W, hWsum, hWmul⟩ :=
    exists_kraus_right_factor (Nat.succ_pos k)
      (fun μ : Fin (k + 1) ↦ M μ.succ * (V : Matrix (Fin 2) (Fin 2) ℂ)) hd hB
  refine ⟨R, fun μ ↦ W μ * (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ, hMR, ?_, fun μ ↦ ?_⟩
  · rw [isSinglePartyKraus_iff]
    calc
      ∑ μ : Fin (k + 1),
          (W μ * (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ)ᴴ *
            (W μ * (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ)
          = (V : Matrix (Fin 2) (Fin 2) ℂ) * (∑ μ : Fin (k + 1), (W μ)ᴴ * W μ) *
              (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc, Finset.mul_sum, Finset.sum_mul]
      _ = 1 := by rw [hWsum, Matrix.mul_one, hV2]
  · calc
      M μ.succ = (M μ.succ * (V : Matrix (Fin 2) (Fin 2) ℂ)) *
            (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
        rw [Matrix.mul_assoc, hV2, Matrix.mul_one]
      _ = (W μ * Matrix.diagonal (fun i ↦ (Real.sqrt (d i) : ℂ))) *
            (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by rw [hWmul μ]
      _ = (W μ * ((V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (V : Matrix (Fin 2) (Fin 2) ℂ))) *
            Matrix.diagonal (fun i ↦ (Real.sqrt (d i) : ℂ)) *
            (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by rw [hV1, Matrix.mul_one]
      _ = (W μ * (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) * R := by
        rw [hR_eq]
        simp only [Matrix.mul_assoc]

private lemma step_term_eq_localAction (a : Fin 3) (B : Matrix (Fin 2) (Fin 2) ℂ)
    (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (ψ : ThreeQubitVec) (g : ThreeQubitVec → ℝ) :
    (let φA := localAction A ψ
     let pA := ‖φA‖ ^ 2
     if pA = 0 then 0
     else pA * (let pB := singlePartyProb a B (((‖φA‖ : ℂ)⁻¹) • φA)
                if pB = 0 then 0
                else pB * g (singlePartyOutcome a B (((‖φA‖ : ℂ)⁻¹) • φA)))) =
      (let φ := localAction (fun i ↦ singleLocalOp a B i * A i) ψ
       let p := ‖φ‖ ^ 2
       if p = 0 then 0 else p * g (((‖φ‖ : ℂ)⁻¹) • φ)) := by
  dsimp only
  set φA := localAction A ψ
  set φ := localAction (fun i ↦ singleLocalOp a B i * A i) ψ
  have hφ : localAction (singleLocalOp a B) φA = φ := localAction_mul _ _ _
  by_cases hpA : ‖φA‖ ^ 2 = 0
  · have hφA0 : φA = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hpA)
    have hφ0 : φ = 0 := by rw [← hφ, hφA0, localAction_zero_right]
    simp [hpA, hφ0]
  · have hnormA : ‖φA‖ ≠ 0 := fun h ↦ hpA (by simp [h])
    have hact : localAction (singleLocalOp a B) (((‖φA‖ : ℂ)⁻¹) • φA) =
        ((‖φA‖ : ℂ)⁻¹) • φ := by
      rw [localAction_smul, hφ]
    have hpB_eq : singlePartyProb a B (((‖φA‖ : ℂ)⁻¹) • φA) =
        (‖φA‖ ^ 2)⁻¹ * ‖φ‖ ^ 2 := by
      rw [singlePartyProb_def, hact, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg φA), mul_pow, inv_pow]
    rw [ite_eq_right hpA]
    by_cases hp : ‖φ‖ ^ 2 = 0
    · have hpB0 : singlePartyProb a B (((‖φA‖ : ℂ)⁻¹) • φA) = 0 := by rw [hpB_eq, hp, mul_zero]
      rw [ite_eq_left hpB0, ite_eq_left hp, mul_zero]
    · have hpB_ne : singlePartyProb a B (((‖φA‖ : ℂ)⁻¹) • φA) ≠ 0 := by
        rw [hpB_eq]
        exact mul_ne_zero (inv_ne_zero hpA) hp
      have hout : singlePartyOutcome a B (((‖φA‖ : ℂ)⁻¹) • φA) = ((‖φ‖ : ℂ)⁻¹) • φ := by
        rw [singlePartyOutcome_def, hact]
        dsimp only
        have hnorm_smul : ‖((‖φA‖ : ℂ)⁻¹) • φ‖ = ‖φA‖⁻¹ * ‖φ‖ := by
          rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg φA)]
        rw [hnorm_smul, Complex.ofReal_mul, Complex.ofReal_inv, mul_inv, inv_inv, smul_smul]
        congr 1
        have hA : (‖φA‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnormA
        field_simp [hA]
      rw [ite_eq_right hpB_ne, ite_eq_right hp, hout, hpB_eq,
        ← mul_assoc (‖φA‖ ^ 2), ← mul_assoc (‖φA‖ ^ 2), mul_inv_cancel₀ hpA, one_mul]

private lemma singleParty_comp_term {a : Fin 3} {N R : Matrix (Fin 2) (Fin 2) ℂ}
    {ψ : ThreeQubitVec} (f : ThreeQubitVec → ℝ) :
    (let pR := singlePartyProb a R ψ
     if pR = 0 then 0
     else pR * (let pN := singlePartyProb a N (singlePartyOutcome a R ψ)
                if pN = 0 then 0
                else pN * f (singlePartyOutcome a N (singlePartyOutcome a R ψ)))) =
      (let p := singlePartyProb a (N * R) ψ
       if p = 0 then 0 else p * f (singlePartyOutcome a (N * R) ψ)) := by
  simpa only [singlePartyProb_def, singlePartyOutcome_def, singleLocalOp_mul] using
    step_term_eq_localAction a N (singleLocalOp a R) ψ f

/-- Every two-outcome single-party monotone is monotone under arbitrary `m`-outcome single-party
Kraus operations. -/
theorem isSinglePartyMonotone_of_twoOutcome {f : ThreeQubitVec → ℝ}
    (hf : IsTwoOutcomeSinglePartyMonotone f) : IsSinglePartyMonotone f := by
  rw [isTwoOutcomeSinglePartyMonotone_iff] at hf
  rw [isSinglePartyMonotone_iff]
  intro ψ hψ a m
  induction m generalizing ψ with
  | zero =>
    intro M hM
    rw [isSinglePartyKraus_iff, Finset.univ_eq_empty, Finset.sum_empty] at hM
    exact False.elim (zero_ne_one hM)
  | succ n ih =>
    cases n with
    | zero =>
      intro M hM
      let M' : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![M 0, 0]
      have hM' : IsSinglePartyKraus M' := by
        rw [isSinglePartyKraus_iff] at hM ⊢
        simpa [M', Fin.sum_univ_two] using hM
      have h2 := hf ψ hψ a M' hM'
      rw [Fin.sum_univ_two] at h2
      have hp1 : singlePartyProb a (M' 1) ψ = 0 := singlePartyProb_zero a ψ
      rw [ite_eq_left hp1, add_zero] at h2
      rw [Fin.sum_univ_one]
      by_cases hp0 : singlePartyProb a (M 0) ψ = 0
      · have hp0' : singlePartyProb a (M' 0) ψ = 0 := hp0
        rw [ite_eq_left hp0'] at h2
        rw [ite_eq_left hp0]
        exact h2
      · have hp0' : singlePartyProb a (M' 0) ψ ≠ 0 := hp0
        rw [ite_eq_right hp0'] at h2
        rw [ite_eq_right hp0]
        exact h2
    | succ k =>
      intro M hM
      obtain ⟨R, N, hMR, hN, hfac⟩ := exists_kraus_split_two_outcome hM
      have h2 := hf ψ hψ a ![M 0, R] hMR
      rw [Fin.sum_univ_two] at h2
      rw [Fin.sum_univ_succ]
      by_cases hpR : singlePartyProb a R ψ = 0
      · have hφR : localAction (singleLocalOp a R) ψ = 0 := by
          rw [singlePartyProb_def] at hpR
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hpR)
        have hzero (μ : Fin (k + 1)) : singlePartyProb a (M μ.succ) ψ = 0 := by
          rw [hfac μ, singlePartyProb_def, ← localAction_singleLocalOp_mul, hφR,
            localAction_zero_right, norm_zero, zero_pow two_ne_zero]
        have hpR' : singlePartyProb a (![M 0, R] 1) ψ = 0 := hpR
        rw [ite_eq_left hpR', add_zero] at h2
        have hsum0 :
            (∑ μ : Fin (k + 1),
              if singlePartyProb a (M μ.succ) ψ = 0 then 0
              else singlePartyProb a (M μ.succ) ψ * f (singlePartyOutcome a (M μ.succ) ψ)) = 0 :=
          Finset.sum_eq_zero fun μ _ ↦ ite_eq_left (hzero μ)
        rw [hsum0, add_zero]
        by_cases hp0 : singlePartyProb a (M 0) ψ = 0
        · have hp0' : singlePartyProb a (![M 0, R] 0) ψ = 0 := hp0
          rw [ite_eq_left hp0'] at h2
          rw [ite_eq_left hp0]
          exact h2
        · have hp0' : singlePartyProb a (![M 0, R] 0) ψ ≠ 0 := hp0
          rw [ite_eq_right hp0'] at h2
          rw [ite_eq_right hp0]
          exact h2
      · have hih := ih (singlePartyOutcome a R ψ) (isNormalizedState_singlePartyOutcome hpR) N hN
        have hmul := mul_le_mul_of_nonneg_left hih (singlePartyProb_nonneg a R ψ)
        rw [Finset.mul_sum] at hmul
        have hsum_eq :
            (∑ μ : Fin (k + 1), singlePartyProb a R ψ *
                (if singlePartyProb a (N μ) (singlePartyOutcome a R ψ) = 0 then 0
                 else singlePartyProb a (N μ) (singlePartyOutcome a R ψ) *
                   f (singlePartyOutcome a (N μ) (singlePartyOutcome a R ψ)))) =
              ∑ μ : Fin (k + 1),
                (if singlePartyProb a (M μ.succ) ψ = 0 then 0
                 else singlePartyProb a (M μ.succ) ψ * f (singlePartyOutcome a (M μ.succ) ψ)) := by
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [hfac μ]
          have hcomp := singleParty_comp_term (a := a) (N := N μ) (R := R) (ψ := ψ) f
          dsimp only at hcomp
          rw [ite_eq_right hpR] at hcomp
          exact hcomp
        rw [hsum_eq] at hmul
        have hpR' : singlePartyProb a (![M 0, R] 1) ψ ≠ 0 := hpR
        rw [ite_eq_right hpR'] at h2
        change (if singlePartyProb a (![M 0, R] 0) ψ = 0 then 0
            else singlePartyProb a (![M 0, R] 0) ψ *
              f (singlePartyOutcome a (![M 0, R] 0) ψ)) +
            singlePartyProb a R ψ * f (singlePartyOutcome a R ψ) ≤ f ψ at h2
        by_cases hp0 : singlePartyProb a (M 0) ψ = 0
        · have hp0' : singlePartyProb a (![M 0, R] 0) ψ = 0 := hp0
          rw [ite_eq_left hp0'] at h2
          rw [ite_eq_left hp0]
          exact (add_le_add le_rfl hmul).trans h2
        · have hp0' : singlePartyProb a (![M 0, R] 0) ψ ≠ 0 := hp0
          rw [ite_eq_right hp0'] at h2
          rw [ite_eq_right hp0]
          exact (add_le_add le_rfl hmul).trans h2

/-- Any function monotone under all one-round single-party Kraus operations is a full pure-LOCC
entanglement monotone. -/
theorem isEntanglementMonotone_of_singleParty {f : ThreeQubitVec → ℝ}
    (hf : IsSinglePartyMonotone f) : IsEntanglementMonotone f := by
  rw [isSinglePartyMonotone_iff] at hf
  rw [isEntanglementMonotone_iff]
  intro ψ hψ P
  induction P generalizing ψ with
  | stop =>
    rw [PureLOCCProtocol.expectedValue_stop]
  | step a m M hM next ih =>
    rw [PureLOCCProtocol.expectedValue_step]
    refine (Finset.sum_le_sum fun μ _ ↦ ?_).trans (hf ψ hψ a m M hM)
    dsimp only
    by_cases hp : singlePartyProb a (M μ) ψ = 0
    · rw [ite_eq_left hp, ite_eq_left hp]
    · rw [ite_eq_right hp, ite_eq_right hp]
      exact mul_le_mul_of_nonneg_left
        (ih μ (singlePartyOutcome a (M μ) ψ) (isNormalizedState_singlePartyOutcome hp))
        (singlePartyProb_nonneg a (M μ) ψ)

/-- Two-outcome single-party LOCC monotonicity implies full pure-LOCC entanglement monotonicity.
-/
theorem isEntanglementMonotone_of_twoOutcome {f : ThreeQubitVec → ℝ}
    (hf : IsTwoOutcomeSinglePartyMonotone f) : IsEntanglementMonotone f :=
  isEntanglementMonotone_of_singleParty (isSinglePartyMonotone_of_twoOutcome hf)

/-- Any nondecreasing concave transformation on a convex domain `s` containing `f ψ` for all
normalized states `ψ` preserves pure-LOCC entanglement monotonicity. -/
theorem isEntanglementMonotone_comp_on {f : ThreeQubitVec → ℝ} {g : ℝ → ℝ} {s : Set ℝ}
    (hf : IsEntanglementMonotone f)
    (hfs : ∀ ψ, QuantumInformation.IsNormalizedState ψ → f ψ ∈ s)
    (hs : Convex ℝ s) (hmono : MonotoneOn g s) (hconc : ConcaveOn ℝ s g) :
    IsEntanglementMonotone (fun ψ ↦ g (f ψ)) := by
  rw [isEntanglementMonotone_iff] at hf
  refine isEntanglementMonotone_of_singleParty ?_
  rw [isSinglePartyMonotone_iff]
  intro ψ hψ a m M hM
  let p : Fin m → ℝ := fun μ ↦ singlePartyProb a (M μ) ψ
  let x : Fin m → ℝ := fun μ ↦ if p μ = 0 then f ψ else f (singlePartyOutcome a (M μ) ψ)
  have hp0 : ∀ μ ∈ (Finset.univ : Finset (Fin m)), 0 ≤ p μ := fun μ _ ↦
    singlePartyProb_nonneg a (M μ) ψ
  have hp1 : ∑ μ : Fin m, p μ = 1 := sum_singlePartyProb_eq_one hM hψ
  have hx : ∀ μ ∈ (Finset.univ : Finset (Fin m)), x μ ∈ s := by
    intro μ _
    dsimp only [x]
    split_ifs with h
    · exact hfs ψ hψ
    · exact hfs _ (isNormalizedState_singlePartyOutcome h)
  have hsum_mem : (∑ μ : Fin m, p μ * x μ) ∈ s := by
    simpa [smul_eq_mul] using hs.sum_mem hp0 hp1 hx
  have hjensen : (∑ μ : Fin m, p μ * g (x μ)) ≤ g (∑ μ : Fin m, p μ * x μ) := by
    simpa [smul_eq_mul] using hconc.le_map_sum hp0 hp1 hx
  have havg : (∑ μ : Fin m, p μ * x μ) ≤ f ψ := by
    have hP := hf ψ hψ (PureLOCCProtocol.step a m M hM (fun _ ↦ .stop))
    rw [PureLOCCProtocol.expectedValue_step] at hP
    refine le_trans (Finset.sum_le_sum fun μ _ ↦ ?_) hP
    rw [PureLOCCProtocol.expectedValue_stop]
    dsimp only [p, x]
    split_ifs with h <;> simp [h]
  have hterm_eq :
      (∑ μ : Fin m, if singlePartyProb a (M μ) ψ = 0 then 0
        else singlePartyProb a (M μ) ψ * g (f (singlePartyOutcome a (M μ) ψ))) =
        ∑ μ : Fin m, p μ * g (x μ) := by
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    dsimp only [p, x]
    split_ifs with h <;> simp [h]
  rw [hterm_eq]
  exact hjensen.trans (hmono hsum_mem (hfs ψ hψ) havg)

/-- Any nondecreasing concave function on `[0, ∞)` preserves pure-LOCC entanglement monotonicity
of nonnegative entanglement monotones. -/
theorem isEntanglementMonotone_comp {f : ThreeQubitVec → ℝ} {g : ℝ → ℝ}
    (hf : IsEntanglementMonotone f) (hf_nonneg : ∀ ψ, 0 ≤ f ψ)
    (hmono : MonotoneOn g (Set.Ici (0 : ℝ))) (hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) g) :
    IsEntanglementMonotone (fun ψ ↦ g (f ψ)) :=
  isEntanglementMonotone_comp_on hf (fun ψ _ ↦ hf_nonneg ψ) (convex_Ici 0) hmono hconc

private lemma expectedValue_nonneg {f : ThreeQubitVec → ℝ} (hf0 : ∀ ψ, 0 ≤ f ψ) :
    ∀ (P : PureLOCCProtocol) (ψ : ThreeQubitVec), 0 ≤ P.expectedValue f ψ
  | .stop, ψ => by rw [PureLOCCProtocol.expectedValue_stop]; exact hf0 ψ
  | .step a m M hM next, ψ => by
    rw [PureLOCCProtocol.expectedValue_step]
    refine Finset.sum_nonneg fun μ _ ↦ ?_
    dsimp only
    split_ifs with hp
    · exact le_rfl
    · exact mul_nonneg (singlePartyProb_nonneg a (M μ) ψ) (expectedValue_nonneg hf0 (next μ) _)

private lemma exists_kraus_complement {m : ℕ} {K : Fin m → Matrix (Fin 2) (Fin 2) ℂ}
    (hK : IsSinglePartyKraus K) (μ : Fin m) :
    ∃ R : Matrix (Fin 2) (Fin 2) ℂ, IsSinglePartyKraus ![K μ, R] := by
  rw [isSinglePartyKraus_iff] at hK
  let S : Matrix (Fin 2) (Fin 2) ℂ := 1 - (K μ)ᴴ * K μ
  have hS_eq : S = ∑ ν ∈ Finset.univ.erase μ, (K ν)ᴴ * K ν := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun ν ↦ (K ν)ᴴ * K ν) (Finset.mem_univ μ)
    rw [hK] at hsplit
    exact (eq_sub_of_add_eq' hsplit).symm
  have hS_psd : S.PosSemidef := by
    rw [hS_eq]
    exact sum_conjTranspose_mul_self_posSemidef (Finset.univ.erase μ) K
  let R := CFC.sqrt S
  have hR_nonneg : 0 ≤ R := CFC.sqrt_nonneg S
  have hR_herm : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp hR_nonneg).isHermitian
  have hR_sq : R * R = S := CFC.sqrt_mul_sqrt_self S (Matrix.nonneg_iff_posSemidef.mpr hS_psd)
  refine ⟨R, ?_⟩
  rw [isSinglePartyKraus_iff, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hR_herm.eq, hR_sq, S]
  abel

private lemma twoOutcome_branch_zero_le {f : ThreeQubitVec → ℝ} (hf0 : ∀ ψ, 0 ≤ f ψ)
    (a : Fin 3) (M R : Matrix (Fin 2) (Fin 2) ℂ) (hMR : IsSinglePartyKraus ![M, R])
    (next : Fin 2 → PureLOCCProtocol) (ψ : ThreeQubitVec) :
    (let p := singlePartyProb a M ψ
     if p = 0 then 0 else p * (next 0).expectedValue f (singlePartyOutcome a M ψ)) ≤
      (PureLOCCProtocol.step a 2 ![M, R] hMR next).expectedValue f ψ := by
  rw [PureLOCCProtocol.expectedValue_step, Fin.sum_univ_two]
  dsimp only
  refine le_add_of_nonneg_right ?_
  by_cases hp : singlePartyProb a R ψ = 0
  · have hp' : singlePartyProb a (![M, R] 1) ψ = 0 := hp
    rw [ite_eq_left hp']
  · have hp' : singlePartyProb a (![M, R] 1) ψ ≠ 0 := hp
    rw [ite_eq_right hp']
    exact mul_nonneg (singlePartyProb_nonneg a (![M, R] 1) ψ)
      (expectedValue_nonneg hf0 (next 1) _)

/-- Any nonnegative pure-LOCC entanglement monotone satisfies Eq. (32) of the source under every
product-Kraus family `M μ 0 ⊗ M μ 1 ⊗ M μ 2` with `∑ μ, (M μ a)ᴴ * M μ a = 1`. -/
theorem productKraus_expectedValue_le_of_isEntanglementMonotone
    {f : ThreeQubitVec → ℝ} (hf : IsEntanglementMonotone f) (hf0 : ∀ ψ, 0 ≤ f ψ)
    {ψ : ThreeQubitVec} (hψ : QuantumInformation.IsNormalizedState ψ)
    {m : ℕ} {M : Fin m → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsProductKrausFamily M) :
    (∑ μ : Fin m,
      let φ := localAction (M μ) ψ
      let p := ‖φ‖ ^ 2
      if p = 0 then 0 else p * f (((‖φ‖ : ℂ)⁻¹) • φ)) ≤ f ψ := by
  rw [isProductKrausFamily_iff] at hM
  choose R₁ hR₁ using fun μ ↦ exists_kraus_complement (hM 1) μ
  choose R₂ hR₂ using fun μ ↦ exists_kraus_complement (hM 2) μ
  let next₂ : Fin m → PureLOCCProtocol := fun μ ↦
    .step 2 2 ![M μ 2, R₂ μ] (hR₂ μ) (fun _ ↦ .stop)
  let next₁ : Fin m → PureLOCCProtocol := fun μ ↦
    .step 1 2 ![M μ 1, R₁ μ] (hR₁ μ) ![next₂ μ, .stop]
  let P : PureLOCCProtocol := .step 0 m (fun μ ↦ M μ 0) (hM 0) next₁
  rw [isEntanglementMonotone_iff] at hf
  have hP := hf ψ hψ P
  rw [PureLOCCProtocol.expectedValue_step] at hP
  refine le_trans (Finset.sum_le_sum fun μ _ ↦ ?_) hP
  have hprod : (fun i ↦ singleLocalOp 2 (M μ 2) i *
      (singleLocalOp 1 (M μ 1) i * singleLocalOp 0 (M μ 0) i)) = M μ := by
    funext i; fin_cases i <;> simp
  have hstep2 (χ : ThreeQubitVec) :
      (let p₂ := singlePartyProb 2 (M μ 2) χ
       if p₂ = 0 then 0 else p₂ * f (singlePartyOutcome 2 (M μ 2) χ)) ≤
        (next₂ μ).expectedValue f χ := by
    simpa [next₂, PureLOCCProtocol.expectedValue_stop] using
      twoOutcome_branch_zero_le hf0 2 (M μ 2) (R₂ μ) (hR₂ μ) (fun _ ↦ .stop) χ
  have hstep1 (χ : ThreeQubitVec) :
      (let p₁ := singlePartyProb 1 (M μ 1) χ
       if p₁ = 0 then 0
       else p₁ * (let p₂ := singlePartyProb 2 (M μ 2) (singlePartyOutcome 1 (M μ 1) χ)
                  if p₂ = 0 then 0
                  else p₂ * f (singlePartyOutcome 2 (M μ 2) (singlePartyOutcome 1 (M μ 1) χ)))) ≤
        (next₁ μ).expectedValue f χ := by
    have hbr := twoOutcome_branch_zero_le hf0 1 (M μ 1) (R₁ μ) (hR₁ μ) ![next₂ μ, .stop] χ
    simp only [Matrix.cons_val_zero] at hbr
    refine le_trans ?_ hbr
    dsimp only
    by_cases hp₁ : singlePartyProb 1 (M μ 1) χ = 0
    · rw [ite_eq_left hp₁, ite_eq_left hp₁]
    · rw [ite_eq_right hp₁, ite_eq_right hp₁]
      exact mul_le_mul_of_nonneg_left (hstep2 _) (singlePartyProb_nonneg 1 (M μ 1) χ)
  have h1 := step_term_eq_localAction 1 (M μ 1) (singleLocalOp 0 (M μ 0)) ψ
    (fun χ ↦ let p₂ := singlePartyProb 2 (M μ 2) χ
             if p₂ = 0 then 0 else p₂ * f (singlePartyOutcome 2 (M μ 2) χ))
  have h2 := step_term_eq_localAction 2 (M μ 2)
    (fun i ↦ singleLocalOp 1 (M μ 1) i * singleLocalOp 0 (M μ 0) i) ψ f
  dsimp only at h1 h2 ⊢
  rw [hprod] at h2
  rw [← h2, ← h1]
  by_cases hp₀ : singlePartyProb 0 (M μ 0) ψ = 0
  · have hp₀' : ‖localAction (singleLocalOp 0 (M μ 0)) ψ‖ ^ 2 = 0 := by
      rwa [← singlePartyProb_def]
    rw [ite_eq_left hp₀', ite_eq_left hp₀]
  · have hp₀' : ‖localAction (singleLocalOp 0 (M μ 0)) ψ‖ ^ 2 ≠ 0 := by
      rwa [← singlePartyProb_def]
    have hsp₀ : ‖localAction (singleLocalOp 0 (M μ 0)) ψ‖ ^ 2 = singlePartyProb 0 (M μ 0) ψ :=
      (singlePartyProb_def _ _ _).symm
    have hso₀ : ((‖localAction (singleLocalOp 0 (M μ 0)) ψ‖ : ℂ)⁻¹) •
        localAction (singleLocalOp 0 (M μ 0)) ψ = singlePartyOutcome 0 (M μ 0) ψ :=
      (singlePartyOutcome_def _ _ _).symm
    rw [ite_eq_right hp₀', ite_eq_right hp₀, hsp₀, hso₀]
    exact mul_le_mul_of_nonneg_left (hstep1 _) (singlePartyProb_nonneg 0 (M μ 0) ψ)

end Papers.arxiv_2511_07617
