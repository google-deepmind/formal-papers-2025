module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Exactly solvable
   multicomponent spinless fermions", arXiv:2502.05455 (v2), https://arxiv.org/abs/2502.05455v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05455.MeixnerEigen
public import Papers.arxiv_2502_05455.FermionAlgebra

/-!
# Exactly Solvable Multi-Meixner Spinless Fermions

Formalizes Section 3.2 of `arXiv:2502.05455v2` (`main.tex:498-548`, equations `(3.15)`–`(3.20)`):
the infinite-lattice spinless fermion system on `FockSpace (Fin n → ℕ)` associated with the
multivariate Meixner Hamiltonian `meixnerHam`.

## Main declarations

* `meixnerModeAnnihilate`, `meixnerModeCreate`, `isCarFamily_meixnerMode`,
  `norm_meixnerModeAnnihilate_le`, `norm_meixnerModeCreate_le`: momentum-space fermion operators,
  adjoint relations, canonical anticommutation relations, and CAR operator norm bounds.
* `hasSum_meixnerModeAnnihilate_inversion`, `hasSum_meixnerModeCreate_inversion`: norm-convergent
  position-space mode inversions.
* `meixnerFermionHamApply`, `meixnerFermionHam`, `meixnerFermionHamDomain`,
  `meixnerFermionHamPMap`, `hasSum_meixnerFermionHam`, `meixnerFermionHam_single`,
  `inner_meixnerFermionHam_eq`, `inner_meixnerFermionHamPMap_eq`: position-space fermion
  Hamiltonian on `fockCore (Fin n → ℕ)` and as an unbounded `LinearPMap` on its dense
  summability domain `meixnerFermionHamDomain`, together with symmetry.
* `hasSum_meixnerFermionHam_diag`, `meixnerModeAnnihilate_mem_fockCore`,
  `meixnerModeCreate_mem_meixnerFermionHamDomain`, `meixnerFermionHam_comm_annihilate`,
  `meixnerFermionHamApply_comm_create`, `meixnerFermionHamPMap_comm_create`,
  `inner_meixnerFermionHam_comm_create`, `hasSum_meixnerFermionHam_comm_create`: diagonalization
  on `fockCore`, exact core annihilation commutator, exact strong creation commutator on
  `meixnerFermionHamDomain`, weak creation commutator, and core-approximant creation commutator.
* `meixnerEnergy_pos_of_ne_zero`, `meixnerFermion_standing_witness`: strict positivity of excited
  mode energies and non-vacuity witness instantiating the standing assumptions.

## Formalization Notes

Because the infinite-lattice Meixner Hamiltonian `H_f` is unbounded on `FockSpace (Fin n → ℕ)`
and momentum-space creators `ĉ_m†` map finite-particle vectors out of `fockCore (Fin n → ℕ)` into
infinite superpositions, `meixnerFermionHamPMap` models `H_f` as an unbounded `LinearPMap` on its
dense summability domain `meixnerFermionHamDomain` (which strictly contains `fockCore`). We prove
that `ĉ_m†` maps `fockCore` into `meixnerFermionHamDomain`
(`meixnerModeCreate_mem_meixnerFermionHamDomain`) and establish the strong commutator
`[H_f, ĉ_m†] ψ = E(m) ĉ_m† ψ` directly on `fockCore` (`meixnerFermionHamApply_comm_create`,
`meixnerFermionHamPMap_comm_create`), alongside the weak (`inner_meixnerFermionHam_comm_create`)
and core-approximant (`hasSum_meixnerFermionHam_comm_create`) forms. Concrete Fock spaces are
real `ℓ²` (`FockSpace`), matching the real-valued Hamiltonian and eigenfunctions in `main.tex`.
-/

namespace Papers.arxiv_2502_05455

open scoped InnerProductSpace Matrix

public section

noncomputable section

/-! ### 1. Momentum-Space Fermion Operators, CAR, and Norm Bounds -/

/-- Momentum-space Meixner annihilation operator `ĉ_m = ∑' x, φ_m(x) c_x` on
`FockSpace (Fin n → ℕ)`. -/
def meixnerModeAnnihilate {n : ℕ} (β : ℝ) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    (hc_inj : Function.Injective c) [LinearOrder (Fin n → ℕ)] (m : Fin n → ℕ) :
    FockSpace (Fin n → ℕ) →L[ℝ] FockSpace (Fin n → ℕ) :=
  smearedAnnihilate (meixnerPhi β c hc hc_inj m)

/-- Unfolding lemma for `meixnerModeAnnihilate`. -/
theorem meixnerModeAnnihilate_def {n : ℕ} (β : ℝ) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    (hc_inj : Function.Injective c) [LinearOrder (Fin n → ℕ)] (m : Fin n → ℕ) :
    meixnerModeAnnihilate β c hc hc_inj m =
      smearedAnnihilate (meixnerPhi β c hc hc_inj m) := (rfl)

/-- Momentum-space Meixner creation operator `ĉ_m† = ∑' x, φ_m(x) c_x†` on
`FockSpace (Fin n → ℕ)`. -/
def meixnerModeCreate {n : ℕ} (β : ℝ) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    (hc_inj : Function.Injective c) [LinearOrder (Fin n → ℕ)] (m : Fin n → ℕ) :
    FockSpace (Fin n → ℕ) →L[ℝ] FockSpace (Fin n → ℕ) :=
  smearedCreate (meixnerPhi β c hc hc_inj m)

/-- Unfolding lemma for `meixnerModeCreate`. -/
theorem meixnerModeCreate_def {n : ℕ} (β : ℝ) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    (hc_inj : Function.Injective c) [LinearOrder (Fin n → ℕ)] (m : Fin n → ℕ) :
    meixnerModeCreate β c hc hc_inj m =
      smearedCreate (meixnerPhi β c hc hc_inj m) := (rfl)

/-- Norm-convergent expansion of `meixnerModeAnnihilate` in position-space annihilators. -/
theorem hasSum_meixnerModeAnnihilate {n : ℕ} {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hc_inj : Function.Injective c) (hc_sum : ∑ i, c i < 1)
    [LinearOrder (Fin n → ℕ)] (m : Fin n → ℕ) :
    HasSum (fun x : Fin n → ℕ ↦ meixnerPhi β c hc hc_inj m x • fockAnnihilateCLM x)
      (meixnerModeAnnihilate β c hc hc_inj m) := by
  rw [meixnerModeAnnihilate_def]
  exact hasSum_smearedAnnihilate (summable_abs_meixnerPhi_row hβ hc hc_inj hc_sum m)

/-- Norm-convergent expansion of `meixnerModeCreate` in position-space creators. -/
theorem hasSum_meixnerModeCreate {n : ℕ} {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hc_inj : Function.Injective c) (hc_sum : ∑ i, c i < 1)
    [LinearOrder (Fin n → ℕ)] (m : Fin n → ℕ) :
    HasSum (fun x : Fin n → ℕ ↦ meixnerPhi β c hc hc_inj m x • fockCreateCLM x)
      (meixnerModeCreate β c hc hc_inj m) := by
  rw [meixnerModeCreate_def]
  exact hasSum_smearedCreate (summable_abs_meixnerPhi_row hβ hc hc_inj hc_sum m)

/-- Adjoint of `meixnerModeCreate` is `meixnerModeAnnihilate`. -/
theorem meixnerModeCreate_adjoint {n : ℕ} {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hc_inj : Function.Injective c) (hc_sum : ∑ i, c i < 1)
    [LinearOrder (Fin n → ℕ)] (m : Fin n → ℕ) :
    ContinuousLinearMap.adjoint (meixnerModeCreate β c hc hc_inj m) =
      meixnerModeAnnihilate β c hc hc_inj m := by
  rw [meixnerModeCreate_def, meixnerModeAnnihilate_def]
  exact smearedCreate_adjoint (summable_abs_meixnerPhi_row hβ hc hc_inj hc_sum m)

/-- Adjoint of `meixnerModeAnnihilate` is `meixnerModeCreate`. -/
theorem meixnerModeAnnihilate_adjoint {n : ℕ} {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hc_inj : Function.Injective c) (hc_sum : ∑ i, c i < 1)
    [LinearOrder (Fin n → ℕ)] (m : Fin n → ℕ) :
    ContinuousLinearMap.adjoint (meixnerModeAnnihilate β c hc hc_inj m) =
      meixnerModeCreate β c hc hc_inj m := by
  rw [meixnerModeAnnihilate_def, meixnerModeCreate_def]
  exact smearedAnnihilate_adjoint (summable_abs_meixnerPhi_row hβ hc hc_inj hc_sum m)

/-- Canonical anticommutation relations for the momentum-space Meixner fermion operators. -/
theorem isCarFamily_meixnerMode {n : ℕ} {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hc_inj : Function.Injective c) (hc_sum : ∑ i, c i < 1)
    [LinearOrder (Fin n → ℕ)] :
    IsCarFamily (meixnerModeAnnihilate β c hc hc_inj) (meixnerModeCreate β c hc hc_inj) := by
  refine ⟨fun m m' ↦ ?_, fun m m' ↦ ?_, fun m m' ↦ ?_⟩
  · rw [meixnerModeAnnihilate_def, meixnerModeCreate_def,
      smearedAnnihilate_mul_smearedCreate_add_swap
        (summable_abs_meixnerPhi_row hβ hc hc_inj hc_sum m)
        (summable_abs_meixnerPhi_row hβ hc hc_inj hc_sum m'),
      (meixnerPhi_orthonormal hβ hc hc_inj hc_sum m m').tsum_eq, ite_smul, one_smul, zero_smul]
  · rw [meixnerModeAnnihilate_def]
    exact smearedAnnihilate_mul_smearedAnnihilate_add_swap
      (summable_abs_meixnerPhi_row hβ hc hc_inj hc_sum m)
      (summable_abs_meixnerPhi_row hβ hc hc_inj hc_sum m')
  · rw [meixnerModeCreate_def]
    exact smearedCreate_mul_smearedCreate_add_swap
      (summable_abs_meixnerPhi_row hβ hc hc_inj hc_sum m)
      (summable_abs_meixnerPhi_row hβ hc hc_inj hc_sum m')

private lemma hasSum_smul_fock {ι : Type*} {I : Type*} (r : ℝ)
    {f : ι → FockSpace I} {a : FockSpace I} (h : HasSum f a) :
    HasSum (fun i ↦ r • f i) (r • a) := by
  let L : FockSpace I →L[ℝ] FockSpace I := r • ContinuousLinearMap.id ℝ (FockSpace I)
  have h1 := h.map L L.continuous
  refine h1.congr_fun fun i ↦ ?_
  simp [L]

private lemma hasSum_apply_fock {ι I : Type*} (ψ : FockSpace I)
    {f : ι → FockSpace I →L[ℝ] FockSpace I} {T : FockSpace I →L[ℝ] FockSpace I}
    (h : HasSum f T) :
    HasSum (fun i ↦ f i ψ) (T ψ) := by
  let ev : (FockSpace I →L[ℝ] FockSpace I) →L[ℝ] FockSpace I :=
    ContinuousLinearMap.apply ℝ (FockSpace I) ψ
  have h1 := h.map ev ev.continuous
  refine h1.congr_fun fun i ↦ ?_
  simp [ev]

private lemma car_norm_sq_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A C : H →L[ℝ] H) (hC : ContinuousLinearMap.adjoint C = A)
    (hcar : A * C + C * A = 1) (φ : H) :
    ‖C φ‖ ^ 2 + ‖A φ‖ ^ 2 = ‖φ‖ ^ 2 := by
  have hA : ContinuousLinearMap.adjoint A = C := by
    rw [← hC, ContinuousLinearMap.adjoint_adjoint]
  have h1 : ⟪C φ, C φ⟫_ℝ = ⟪φ, A (C φ)⟫_ℝ := by
    rw [← hA, ContinuousLinearMap.adjoint_inner_left]
  have h2 : ⟪A φ, A φ⟫_ℝ = ⟪φ, C (A φ)⟫_ℝ := by
    rw [← hC, ContinuousLinearMap.adjoint_inner_left]
  calc
    ‖C φ‖ ^ 2 + ‖A φ‖ ^ 2
      = ⟪C φ, C φ⟫_ℝ + ⟪A φ, A φ⟫_ℝ := by simp only [real_inner_self_eq_norm_sq]
    _ = ⟪φ, A (C φ)⟫_ℝ + ⟪φ, C (A φ)⟫_ℝ := by rw [h1, h2]
    _ = ⟪φ, (A * C + C * A) φ⟫_ℝ := by
        rw [add_apply, mul_apply_eq_comp, mul_apply_eq_comp, inner_add_right]
    _ = ‖φ‖ ^ 2 := by rw [hcar, one_apply_eq_self, real_inner_self_eq_norm_sq]

/-- CAR operator norm bound `‖ĉ_m‖ ≤ 1`. -/
theorem norm_meixnerModeAnnihilate_le {n : ℕ} {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hc_inj : Function.Injective c) (hc_sum : ∑ i, c i < 1)
    [LinearOrder (Fin n → ℕ)] (m : Fin n → ℕ) :
    ‖meixnerModeAnnihilate β c hc hc_inj m‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ ?_
  have hcar := (isCarFamily_meixnerMode hβ hc hc_inj hc_sum).anticomm_create_annihilate m m
  simp only [↓reduceIte] at hcar
  have hsq := car_norm_sq_add (meixnerModeAnnihilate β c hc hc_inj m)
    (meixnerModeCreate β c hc hc_inj m) (meixnerModeCreate_adjoint hβ hc hc_inj hc_sum m) hcar φ
  have hle : ‖meixnerModeAnnihilate β c hc hc_inj m φ‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
    nlinarith [sq_nonneg ‖meixnerModeCreate β c hc hc_inj m φ‖]
  rw [one_mul]
  nlinarith [norm_nonneg (meixnerModeAnnihilate β c hc hc_inj m φ), norm_nonneg φ]

/-- CAR operator norm bound `‖ĉ_m†‖ ≤ 1`. -/
theorem norm_meixnerModeCreate_le {n : ℕ} {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hc_inj : Function.Injective c) (hc_sum : ∑ i, c i < 1)
    [LinearOrder (Fin n → ℕ)] (m : Fin n → ℕ) :
    ‖meixnerModeCreate β c hc hc_inj m‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ ?_
  have hcar := (isCarFamily_meixnerMode hβ hc hc_inj hc_sum).anticomm_create_annihilate m m
  simp only [↓reduceIte] at hcar
  have hsq := car_norm_sq_add (meixnerModeAnnihilate β c hc hc_inj m)
    (meixnerModeCreate β c hc hc_inj m) (meixnerModeCreate_adjoint hβ hc hc_inj hc_sum m) hcar φ
  have hle : ‖meixnerModeCreate β c hc hc_inj m φ‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
    nlinarith [sq_nonneg ‖meixnerModeAnnihilate β c hc hc_inj m φ‖]
  rw [one_mul]
  nlinarith [norm_nonneg (meixnerModeCreate β c hc hc_inj m φ), norm_nonneg φ]

/-! ### 2. Norm-Convergent Mode Inversion -/

private lemma fockAnnihilateCLM_single_pi {n : ℕ} [LinearOrder (Fin n → ℕ)]
    (y : Fin n → ℕ) (s : Finset (Fin n → ℕ)) (r : ℝ) :
    fockAnnihilateCLM y (lp.single 2 s r) =
      if y ∈ s then
        ((TauCeti.ExteriorAlgebra.basisEraseSign y s : ℤ) : ℝ) •
          lp.single 2 (s.erase y) r
      else 0 := by
  convert fockAnnihilateCLM_single y s r

private lemma meixnerModeAnnihilate_single {n : ℕ} {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hc_inj : Function.Injective c) (hc_sum : ∑ i, c i < 1)
    [LinearOrder (Fin n → ℕ)] (m : Fin n → ℕ) (s : Finset (Fin n → ℕ)) (r : ℝ) :
    meixnerModeAnnihilate β c hc hc_inj m (lp.single 2 s r) =
      ∑ y ∈ s, meixnerPhi β c hc hc_inj m y • fockAnnihilateCLM y (lp.single 2 s r) := by
  let ψ : FockSpace (Fin n → ℕ) := lp.single 2 s r
  have h1 : HasSum (fun y : Fin n → ℕ ↦
      meixnerPhi β c hc hc_inj m y • fockAnnihilateCLM y ψ)
      (meixnerModeAnnihilate β c hc hc_inj m ψ) := by
    refine (hasSum_apply_fock ψ
      (hasSum_meixnerModeAnnihilate hβ hc hc_inj hc_sum m)).congr_fun fun y ↦ ?_
    simp
  have h2 : HasSum (fun y : Fin n → ℕ ↦
      meixnerPhi β c hc hc_inj m y • fockAnnihilateCLM y ψ)
      (∑ y ∈ s, meixnerPhi β c hc hc_inj m y • fockAnnihilateCLM y ψ) := by
    refine hasSum_sum_of_ne_finset_zero fun y hy ↦ ?_
    rw [show ψ = lp.single 2 s r from rfl, fockAnnihilateCLM_single_pi, ite_eq_right hy, smul_zero]
  exact h1.unique h2

/-- Norm-convergent position-space inversion `∑' m, φ_m(x) ĉ_m = c_x`. -/
theorem hasSum_meixnerModeAnnihilate_inversion {n : ℕ} {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hc_inj : Function.Injective c) (hc_sum : ∑ i, c i < 1)
    [LinearOrder (Fin n → ℕ)] (x : Fin n → ℕ) :
    HasSum (fun m : Fin n → ℕ ↦
        meixnerPhi β c hc hc_inj m x • meixnerModeAnnihilate β c hc hc_inj m)
      (fockAnnihilateCLM x) := by
  have hsum : Summable fun m : Fin n → ℕ ↦
      meixnerPhi β c hc hc_inj m x • meixnerModeAnnihilate β c hc hc_inj m := by
    refine Summable.of_norm_bounded (summable_abs_meixnerPhi_col hβ hc hc_inj hc_sum x)
      fun m ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (norm_meixnerModeAnnihilate_le hβ hc hc_inj hc_sum m)
  let T : FockSpace (Fin n → ℕ) →L[ℝ] FockSpace (Fin n → ℕ) :=
    ∑' m : Fin n → ℕ, meixnerPhi β c hc hc_inj m x • meixnerModeAnnihilate β c hc hc_inj m
  have hT : HasSum (fun m : Fin n → ℕ ↦
      meixnerPhi β c hc hc_inj m x • meixnerModeAnnihilate β c hc hc_inj m) T := hsum.hasSum
  have hcore : ∀ φ ∈ fockCore (Fin n → ℕ), T φ = fockAnnihilateCLM x φ := by
    intro φ hφ
    refine fockCore_induction (motive := fun ξ ↦ T ξ = fockAnnihilateCLM x ξ)
      (fun s ↦ ?_) (by simp)
      (fun ψ₁ ψ₂ _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
      (fun r ψ _ h ↦ by simp only [map_smul, h]) hφ
    let ψs : FockSpace (Fin n → ℕ) := lp.single 2 s (1 : ℝ)
    let evals :
        (FockSpace (Fin n → ℕ) →L[ℝ] FockSpace (Fin n → ℕ)) →L[ℝ] FockSpace (Fin n → ℕ) :=
      ContinuousLinearMap.apply ℝ (FockSpace (Fin n → ℕ)) ψs
    have h1 : HasSum (fun m : Fin n → ℕ ↦
        meixnerPhi β c hc hc_inj m x •
          meixnerModeAnnihilate β c hc hc_inj m ψs)
        (T ψs) := by
      have h1a := hT.map evals evals.continuous
      refine h1a.congr_fun fun m ↦ ?_
      simp [evals]
    have h2 : HasSum (fun m : Fin n → ℕ ↦
        meixnerPhi β c hc hc_inj m x •
          meixnerModeAnnihilate β c hc hc_inj m ψs)
        (fockAnnihilateCLM x ψs) := by
      have hcomp : HasSum (fun m : Fin n → ℕ ↦ ∑ y ∈ s,
          (meixnerPhi β c hc hc_inj m x * meixnerPhi β c hc hc_inj m y) •
            fockAnnihilateCLM y ψs)
          (∑ y ∈ s, (if x = y then (1 : ℝ) else 0) • fockAnnihilateCLM y ψs) :=
        hasSum_sum fun y _ ↦
          (meixnerPhi_complete hβ hc hc_inj hc_sum x y).smul_const (fockAnnihilateCLM y ψs)
      have hsum_eq : (∑ y ∈ s, (if x = y then (1 : ℝ) else 0) • fockAnnihilateCLM y ψs) =
          fockAnnihilateCLM x ψs := by
        by_cases hxs : x ∈ s
        · rw [Finset.sum_eq_single_of_mem x hxs]
          · simp
          · intro y _ hyx; simp [hyx.symm]
        · have hzero : ∀ y ∈ s,
              (if x = y then (1 : ℝ) else 0) • fockAnnihilateCLM y ψs = 0 := by
            intro y hy
            have hxy : x ≠ y := fun h ↦ hxs (h ▸ hy)
            simp [hxy]
          rw [Finset.sum_eq_zero hzero, show ψs = lp.single 2 s (1 : ℝ) from rfl,
            fockAnnihilateCLM_single_pi, ite_eq_right hxs]
      rw [hsum_eq] at hcomp
      refine hcomp.congr_fun fun m ↦ ?_
      rw [show ψs = lp.single 2 s (1 : ℝ) from rfl,
        meixnerModeAnnihilate_single hβ hc hc_inj hc_sum m s 1, Finset.smul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [smul_smul]
    exact h1.unique h2
  have hdense : Dense (fockCore (Fin n → ℕ) : Set (FockSpace (Fin n → ℕ))) :=
    dense_iff_closure_eq.2 (congrArg SetLike.coe (fockCore_dense (Fin n → ℕ)))
  have heq : T = fockAnnihilateCLM x :=
    DFunLike.coe_injective
      (Continuous.ext_on hdense T.continuous (fockAnnihilateCLM x).continuous hcore)
  rwa [← heq]

/-- Norm-convergent position-space inversion `∑' m, φ_m(x) ĉ_m† = c_x†`. -/
theorem hasSum_meixnerModeCreate_inversion {n : ℕ} {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hc_inj : Function.Injective c) (hc_sum : ∑ i, c i < 1)
    [LinearOrder (Fin n → ℕ)] (x : Fin n → ℕ) :
    HasSum (fun m : Fin n → ℕ ↦
        meixnerPhi β c hc hc_inj m x • meixnerModeCreate β c hc hc_inj m)
      (fockCreateCLM x) := by
  have hsum : Summable fun m : Fin n → ℕ ↦
      meixnerPhi β c hc hc_inj m x • meixnerModeCreate β c hc hc_inj m := by
    refine Summable.of_norm_bounded (summable_abs_meixnerPhi_col hβ hc hc_inj hc_sum x)
      fun m ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (norm_meixnerModeCreate_le hβ hc hc_inj hc_sum m)
  let S : FockSpace (Fin n → ℕ) →L[ℝ] FockSpace (Fin n → ℕ) :=
    ∑' m : Fin n → ℕ, meixnerPhi β c hc hc_inj m x • meixnerModeCreate β c hc hc_inj m
  have hS : HasSum (fun m : Fin n → ℕ ↦
      meixnerPhi β c hc hc_inj m x • meixnerModeCreate β c hc hc_inj m) S := hsum.hasSum
  have heq : S = fockCreateCLM x := by
    refine ContinuousLinearMap.ext fun ψ ↦ ?_
    refine ext_inner_left ℝ fun φ ↦ ?_
    let evalψ :
        (FockSpace (Fin n → ℕ) →L[ℝ] FockSpace (Fin n → ℕ)) →L[ℝ] FockSpace (Fin n → ℕ) :=
      ContinuousLinearMap.apply ℝ (FockSpace (Fin n → ℕ)) ψ
    let evalφ :
        (FockSpace (Fin n → ℕ) →L[ℝ] FockSpace (Fin n → ℕ)) →L[ℝ] FockSpace (Fin n → ℕ) :=
      ContinuousLinearMap.apply ℝ (FockSpace (Fin n → ℕ)) φ
    have h1 : HasSum (fun m : Fin n → ℕ ↦
        ⟪φ, (meixnerPhi β c hc hc_inj m x • meixnerModeCreate β c hc hc_inj m) ψ⟫_ℝ)
        ⟪φ, S ψ⟫_ℝ := by
      have h1a : HasSum (fun m : Fin n → ℕ ↦
          (meixnerPhi β c hc hc_inj m x • meixnerModeCreate β c hc hc_inj m) ψ) (S ψ) := by
        have h1a' := hS.map evalψ evalψ.continuous
        refine h1a'.congr_fun fun m ↦ ?_
        simp [evalψ]
      have h1b := h1a.map (InnerProductSpace.toDual ℝ (FockSpace (Fin n → ℕ)) φ)
        (InnerProductSpace.toDual ℝ (FockSpace (Fin n → ℕ)) φ).continuous
      rw [InnerProductSpace.toDual_apply_apply] at h1b
      refine h1b.congr_fun fun m ↦ ?_
      simp only [Function.comp_apply, InnerProductSpace.toDual_apply_apply, smul_apply,
        inner_smul_right]
    have h2 : HasSum (fun m : Fin n → ℕ ↦
        ⟪(meixnerPhi β c hc hc_inj m x • meixnerModeAnnihilate β c hc hc_inj m) φ, ψ⟫_ℝ)
        ⟪fockAnnihilateCLM x φ, ψ⟫_ℝ := by
      have h2a : HasSum (fun m : Fin n → ℕ ↦
          (meixnerPhi β c hc hc_inj m x • meixnerModeAnnihilate β c hc hc_inj m) φ)
          (fockAnnihilateCLM x φ) := by
        have h2a' := (hasSum_meixnerModeAnnihilate_inversion hβ hc hc_inj hc_sum x).map
          evalφ evalφ.continuous
        refine h2a'.congr_fun fun m ↦ ?_
        simp [evalφ]
      have h2b := h2a.map (InnerProductSpace.toDual ℝ (FockSpace (Fin n → ℕ)) ψ)
        (InnerProductSpace.toDual ℝ (FockSpace (Fin n → ℕ)) ψ).continuous
      rw [InnerProductSpace.toDual_apply_apply, real_inner_comm] at h2b
      refine h2b.congr_fun fun m ↦ ?_
      simp only [Function.comp_apply, InnerProductSpace.toDual_apply_apply, smul_apply,
        inner_smul_right, real_inner_comm]
    have h2' : HasSum (fun m : Fin n → ℕ ↦
        ⟪φ, (meixnerPhi β c hc hc_inj m x • meixnerModeCreate β c hc hc_inj m) ψ⟫_ℝ)
        ⟪φ, fockCreateCLM x ψ⟫_ℝ := by
      rw [← fockCreateCLM_adjoint x, ContinuousLinearMap.adjoint_inner_left] at h2
      refine h2.congr_fun fun m ↦ ?_
      simp only [smul_apply, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, ← meixnerModeCreate_adjoint hβ hc hc_inj hc_sum m,
        ContinuousLinearMap.adjoint_inner_left]
    exact h1.unique h2'
  rwa [← heq]

/-! ### 3. Position-Space Fermion Hamiltonian on `fockCore` -/

/-- Position-space Meixner fermion Hamiltonian action
`H_f φ = ∑' (x, y), H(x, y) c_x† (c_y φ)`. -/
def meixnerFermionHamApply {n : ℕ} (β : ℝ) (c : Fin n → ℝ) [LinearOrder (Fin n → ℕ)]
    (φ : FockSpace (Fin n → ℕ)) : FockSpace (Fin n → ℕ) :=
  ∑' p : (Fin n → ℕ) × (Fin n → ℕ),
    meixnerHam β c p.1 p.2 • fockCreateCLM p.1 (fockAnnihilateCLM p.2 φ)

/-- Unfolding lemma for `meixnerFermionHamApply`. -/
theorem meixnerFermionHamApply_def {n : ℕ} (β : ℝ) (c : Fin n → ℝ) [LinearOrder (Fin n → ℕ)]
    (φ : FockSpace (Fin n → ℕ)) :
    meixnerFermionHamApply β c φ =
      ∑' p : (Fin n → ℕ) × (Fin n → ℕ),
        meixnerHam β c p.1 p.2 • fockCreateCLM p.1 (fockAnnihilateCLM p.2 φ) := (rfl)

private lemma meixnerFermionHamApply_eq_finset_sum {n : ℕ} (β : ℝ) (c : Fin n → ℝ)
    [LinearOrder (Fin n → ℕ)] (φ : FockSpace (Fin n → ℕ)) (S : Finset (Fin n → ℕ))
    (hS : ∀ y ∉ S, fockAnnihilateCLM y φ = 0) :
    HasSum (fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦
        meixnerHam β c p.1 p.2 • fockCreateCLM p.1 (fockAnnihilateCLM p.2 φ))
      (∑ y ∈ S, ∑ x ∈ meixnerNeighbors y,
        meixnerHam β c x y • fockCreateCLM x (fockAnnihilateCLM y φ)) := by
  let P : Finset ((Fin n → ℕ) × (Fin n → ℕ)) := (S.biUnion meixnerNeighbors) ×ˢ S
  have hzero : ∀ p ∉ P,
      meixnerHam β c p.1 p.2 • fockCreateCLM p.1 (fockAnnihilateCLM p.2 φ) = 0 := by
    intro p hp
    by_cases hp2 : p.2 ∈ S
    · have hp1 : p.1 ∉ meixnerNeighbors p.2 := fun h ↦
        hp (Finset.mem_product.2 ⟨Finset.mem_biUnion.2 ⟨p.2, hp2, h⟩, hp2⟩)
      rw [meixnerHam_eq_zero_of_not_mem_meixnerNeighbors β c hp1, zero_smul]
    · rw [hS p.2 hp2, map_zero, smul_zero]
  have hsum_eq : (∑ p ∈ P,
      meixnerHam β c p.1 p.2 • fockCreateCLM p.1 (fockAnnihilateCLM p.2 φ)) =
      ∑ y ∈ S, ∑ x ∈ meixnerNeighbors y,
        meixnerHam β c x y • fockCreateCLM x (fockAnnihilateCLM y φ) := by
    rw [Finset.sum_product_right]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    symm
    refine Finset.sum_subset (Finset.subset_biUnion_of_mem meixnerNeighbors hy)
      fun x _ hx ↦ ?_
    rw [meixnerHam_eq_zero_of_not_mem_meixnerNeighbors β c hx, zero_smul]
  rw [← hsum_eq]
  exact hasSum_sum_of_ne_finset_zero hzero

/-- `meixnerFermionHamApply` maps the algebraic core `fockCore (Fin n → ℕ)` into itself. -/
theorem meixnerFermionHamApply_mem_fockCore {n : ℕ} (β : ℝ) (c : Fin n → ℝ)
    [LinearOrder (Fin n → ℕ)] {ψ : FockSpace (Fin n → ℕ)}
    (hψ : ψ ∈ fockCore (Fin n → ℕ)) :
    meixnerFermionHamApply β c ψ ∈ fockCore (Fin n → ℕ) := by
  obtain ⟨S, hS⟩ := exists_finset_fockAnnihilate_eq_zero hψ
  rw [meixnerFermionHamApply_def, (meixnerFermionHamApply_eq_finset_sum β c ψ S hS).tsum_eq]
  refine Submodule.sum_mem _ fun y _ ↦ Submodule.sum_mem _ fun x _ ↦
    Submodule.smul_mem _ _ (fockCreateCLM_mem_fockCore x (fockAnnihilateCLM_mem_fockCore y hψ))

private lemma meixnerFermionHamApply_add {n : ℕ} (β : ℝ) (c : Fin n → ℝ)
    [LinearOrder (Fin n → ℕ)] {ψ χ : FockSpace (Fin n → ℕ)}
    (hψ : ψ ∈ fockCore (Fin n → ℕ)) (hχ : χ ∈ fockCore (Fin n → ℕ)) :
    meixnerFermionHamApply β c (ψ + χ) =
      meixnerFermionHamApply β c ψ + meixnerFermionHamApply β c χ := by
  obtain ⟨S₁, hS₁⟩ := exists_finset_fockAnnihilate_eq_zero hψ
  obtain ⟨S₂, hS₂⟩ := exists_finset_fockAnnihilate_eq_zero hχ
  have hs₁ := meixnerFermionHamApply_eq_finset_sum β c ψ S₁ hS₁
  have hs₂ := meixnerFermionHamApply_eq_finset_sum β c χ S₂ hS₂
  have hs := hs₁.add hs₂
  have hs' : HasSum (fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦
      meixnerHam β c p.1 p.2 • fockCreateCLM p.1 (fockAnnihilateCLM p.2 (ψ + χ)))
      (meixnerFermionHamApply β c ψ + meixnerFermionHamApply β c χ) := by
    rw [meixnerFermionHamApply_def, meixnerFermionHamApply_def, hs₁.tsum_eq, hs₂.tsum_eq]
    refine hs.congr_fun fun p ↦ ?_
    simp only [map_add, smul_add]
  exact hs'.tsum_eq

private lemma meixnerFermionHamApply_smul {n : ℕ} (β : ℝ) (c : Fin n → ℝ)
    [LinearOrder (Fin n → ℕ)] (r : ℝ) {ψ : FockSpace (Fin n → ℕ)}
    (hψ : ψ ∈ fockCore (Fin n → ℕ)) :
    meixnerFermionHamApply β c (r • ψ) = r • meixnerFermionHamApply β c ψ := by
  obtain ⟨S, hS⟩ := exists_finset_fockAnnihilate_eq_zero hψ
  have hs := meixnerFermionHamApply_eq_finset_sum β c ψ S hS
  have hts : meixnerFermionHamApply β c ψ =
      ∑ y ∈ S, ∑ x ∈ meixnerNeighbors y,
        meixnerHam β c x y • fockCreateCLM x (fockAnnihilateCLM y ψ) := by
    rw [meixnerFermionHamApply_def, hs.tsum_eq]
  have hs' : HasSum (fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦
      meixnerHam β c p.1 p.2 • fockCreateCLM p.1 (fockAnnihilateCLM p.2 (r • ψ)))
      (r • meixnerFermionHamApply β c ψ) := by
    rw [hts]
    refine (hasSum_smul_fock r hs).congr_fun fun p ↦ ?_
    rw [map_smul, map_smul, smul_comm r]
  exact hs'.tsum_eq

/-- Position-space Meixner fermion Hamiltonian as an `ℝ`-linear map on `fockCore (Fin n → ℕ)`. -/
def meixnerFermionHam {n : ℕ} (β : ℝ) (c : Fin n → ℝ) [LinearOrder (Fin n → ℕ)] :
    fockCore (Fin n → ℕ) →ₗ[ℝ] fockCore (Fin n → ℕ) where
  toFun ψ := ⟨meixnerFermionHamApply β c ψ.1, meixnerFermionHamApply_mem_fockCore β c ψ.2⟩
  map_add' ψ χ := Subtype.ext (meixnerFermionHamApply_add β c ψ.2 χ.2)
  map_smul' r ψ := Subtype.ext (meixnerFermionHamApply_smul β c r ψ.2)

/-- Unfolding lemma for `meixnerFermionHam`. -/
theorem meixnerFermionHam_def {n : ℕ} (β : ℝ) (c : Fin n → ℝ) [LinearOrder (Fin n → ℕ)]
    (ψ : fockCore (Fin n → ℕ)) :
    (meixnerFermionHam β c ψ).1 = meixnerFermionHamApply β c ψ.1 := (rfl)

/-- Unconditional convergence of the position-space Hamiltonian series on `fockCore`. -/
theorem hasSum_meixnerFermionHam {n : ℕ} (β : ℝ) (c : Fin n → ℝ)
    [LinearOrder (Fin n → ℕ)] (ψ : fockCore (Fin n → ℕ)) :
    HasSum (fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦
        meixnerHam β c p.1 p.2 • fockCreateCLM p.1 (fockAnnihilateCLM p.2 ψ.1))
      (meixnerFermionHam β c ψ).1 := by
  obtain ⟨S, hS⟩ := exists_finset_fockAnnihilate_eq_zero ψ.2
  have hs := meixnerFermionHamApply_eq_finset_sum β c ψ.1 S hS
  rwa [meixnerFermionHam_def, meixnerFermionHamApply_def, hs.tsum_eq]

/-- Finite-sum evaluation of `meixnerFermionHamApply` on an occupation basis vector. -/
theorem meixnerFermionHam_single {n : ℕ} (β : ℝ) (c : Fin n → ℝ)
    [LinearOrder (Fin n → ℕ)] (s : Finset (Fin n → ℕ)) (a : ℝ) :
    meixnerFermionHamApply β c (lp.single 2 s a) =
      ∑ y ∈ s, ∑ x ∈ meixnerNeighbors y,
        meixnerHam β c x y • fockCreateCLM x (fockAnnihilateCLM y (lp.single 2 s a)) := by
  have hs : ∀ y ∉ s, fockAnnihilateCLM y (lp.single 2 s a) = 0 := fun y hy ↦ by
    rw [fockAnnihilateCLM_single_pi, ite_eq_right hy]
  rw [meixnerFermionHamApply_def,
    (meixnerFermionHamApply_eq_finset_sum β c (lp.single 2 s a) s hs).tsum_eq]

/-- Symmetry of `meixnerFermionHam` on the dense algebraic core `fockCore`. -/
theorem inner_meixnerFermionHam_eq {n : ℕ} (β : ℝ) (c : Fin n → ℝ)
    [LinearOrder (Fin n → ℕ)] (ψ χ : fockCore (Fin n → ℕ)) :
    ⟪(meixnerFermionHam β c ψ).1, χ.1⟫_ℝ = ⟪ψ.1, (meixnerFermionHam β c χ).1⟫_ℝ := by
  have h1 : HasSum (fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦
      meixnerHam β c p.1 p.2 *
        ⟪fockCreateCLM p.1 (fockAnnihilateCLM p.2 ψ.1), χ.1⟫_ℝ)
      ⟪(meixnerFermionHam β c ψ).1, χ.1⟫_ℝ := by
    have h1a := (hasSum_meixnerFermionHam β c ψ).map
      (InnerProductSpace.toDual ℝ (FockSpace (Fin n → ℕ)) χ.1)
      (InnerProductSpace.toDual ℝ (FockSpace (Fin n → ℕ)) χ.1).continuous
    rw [InnerProductSpace.toDual_apply_apply, real_inner_comm] at h1a
    refine h1a.congr_fun fun p ↦ ?_
    simp only [Function.comp_apply, InnerProductSpace.toDual_apply_apply,
      inner_smul_right, real_inner_comm]
  have h2_raw : HasSum (fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦
      meixnerHam β c p.1 p.2 *
        ⟪ψ.1, fockCreateCLM p.1 (fockAnnihilateCLM p.2 χ.1)⟫_ℝ)
      ⟪ψ.1, (meixnerFermionHam β c χ).1⟫_ℝ := by
    have h2a := (hasSum_meixnerFermionHam β c χ).map
      (InnerProductSpace.toDual ℝ (FockSpace (Fin n → ℕ)) ψ.1)
      (InnerProductSpace.toDual ℝ (FockSpace (Fin n → ℕ)) ψ.1).continuous
    rw [InnerProductSpace.toDual_apply_apply] at h2a
    refine h2a.congr_fun fun p ↦ ?_
    simp only [Function.comp_apply, InnerProductSpace.toDual_apply_apply, inner_smul_right]
  have h2 : HasSum (fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦
      meixnerHam β c p.1 p.2 *
        ⟪fockCreateCLM p.1 (fockAnnihilateCLM p.2 ψ.1), χ.1⟫_ℝ)
      ⟪ψ.1, (meixnerFermionHam β c χ).1⟫_ℝ := by
    have hsw := (Equiv.hasSum_iff (Equiv.prodComm (Fin n → ℕ) (Fin n → ℕ))).2 h2_raw
    refine hsw.congr_fun fun p ↦ ?_
    simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    rw [meixnerHam_symm β c p.2 p.1, ← fockAnnihilateCLM_adjoint p.2,
      ContinuousLinearMap.adjoint_inner_right, ← fockCreateCLM_adjoint p.1,
      ContinuousLinearMap.adjoint_inner_right]
  exact h1.unique h2

/-- Natural summability domain of the unbounded Meixner fermion Hamiltonian `H_f` on
`FockSpace (Fin n → ℕ)`. -/
def meixnerFermionHamDomain {n : ℕ} (β : ℝ) (c : Fin n → ℝ) [LinearOrder (Fin n → ℕ)] :
    Submodule ℝ (FockSpace (Fin n → ℕ)) where
  carrier := {φ | Summable fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦
    meixnerHam β c p.1 p.2 • fockCreateCLM p.1 (fockAnnihilateCLM p.2 φ)}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, map_zero, smul_zero]
    exact summable_zero
  add_mem' {φ₁ φ₂} h₁ h₂ := by
    simpa only [Set.mem_ofPred_eq, map_add, smul_add] using h₁.add h₂
  smul_mem' r {φ} h := by
    have h' := (hasSum_smul_fock r h.hasSum).summable
    refine h'.congr fun p ↦ ?_
    simp [map_smul, smul_comm r]

/-- Membership characterization for `meixnerFermionHamDomain`. -/
theorem mem_meixnerFermionHamDomain_iff {n : ℕ} (β : ℝ) (c : Fin n → ℝ)
    [LinearOrder (Fin n → ℕ)] (φ : FockSpace (Fin n → ℕ)) :
    φ ∈ meixnerFermionHamDomain β c ↔
      Summable fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦
        meixnerHam β c p.1 p.2 • fockCreateCLM p.1 (fockAnnihilateCLM p.2 φ) :=
  Iff.rfl

/-- `meixnerFermionHamDomain` contains the dense algebraic core `fockCore (Fin n → ℕ)`. -/
theorem fockCore_le_meixnerFermionHamDomain {n : ℕ} (β : ℝ) (c : Fin n → ℝ)
    [LinearOrder (Fin n → ℕ)] :
    fockCore (Fin n → ℕ) ≤ meixnerFermionHamDomain β c :=
  fun φ hφ ↦ (hasSum_meixnerFermionHam β c ⟨φ, hφ⟩).summable

/-- Density of `meixnerFermionHamDomain β c` in `FockSpace (Fin n → ℕ)`. -/
theorem meixnerFermionHamDomain_dense {n : ℕ} (β : ℝ) (c : Fin n → ℝ)
    [LinearOrder (Fin n → ℕ)] :
    (meixnerFermionHamDomain β c).topologicalClosure = ⊤ := by
  rw [eq_top_iff, ← fockCore_dense (Fin n → ℕ)]
  exact Submodule.topologicalClosure_mono (fockCore_le_meixnerFermionHamDomain β c)

/-- Convergence of the position-space Hamiltonian series on `meixnerFermionHamDomain`. -/
theorem hasSum_meixnerFermionHamApply {n : ℕ} (β : ℝ) (c : Fin n → ℝ)
    [LinearOrder (Fin n → ℕ)] {φ : FockSpace (Fin n → ℕ)}
    (hφ : φ ∈ meixnerFermionHamDomain β c) :
    HasSum (fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦
        meixnerHam β c p.1 p.2 • fockCreateCLM p.1 (fockAnnihilateCLM p.2 φ))
      (meixnerFermionHamApply β c φ) :=
  hφ.hasSum

/-- Unbounded Meixner fermion Hamiltonian `H_f` as a densely defined `LinearPMap` on
`meixnerFermionHamDomain β c`. -/
@[expose] def meixnerFermionHamPMap {n : ℕ} (β : ℝ) (c : Fin n → ℝ) [LinearOrder (Fin n → ℕ)] :
    FockSpace (Fin n → ℕ) →ₗ.[ℝ] FockSpace (Fin n → ℕ) where
  domain := meixnerFermionHamDomain β c
  toFun :=
    { toFun := fun φ ↦ meixnerFermionHamApply β c φ.1
      map_add' := fun φ₁ φ₂ ↦ by
        have h1 := hasSum_meixnerFermionHamApply β c φ₁.2
        have h2 := hasSum_meixnerFermionHamApply β c φ₂.2
        have h12 := hasSum_meixnerFermionHamApply β c
          ((meixnerFermionHamDomain β c).add_mem φ₁.2 φ₂.2)
        exact h12.unique ((h1.add h2).congr_fun fun p ↦ by simp [map_add, smul_add])
      map_smul' := fun r φ ↦ by
        have h := hasSum_meixnerFermionHamApply β c φ.2
        have hr := hasSum_meixnerFermionHamApply β c
          ((meixnerFermionHamDomain β c).smul_mem r φ.2)
        exact hr.unique ((h.const_smul r).congr_fun fun p ↦ by
          simp [map_smul, smul_comm r]) }

/-- Unfolding lemma for `meixnerFermionHamPMap`. -/
theorem meixnerFermionHamPMap_def {n : ℕ} (β : ℝ) (c : Fin n → ℝ) [LinearOrder (Fin n → ℕ)]
    (φ : meixnerFermionHamDomain β c) :
    meixnerFermionHamPMap β c φ = meixnerFermionHamApply β c φ.1 := (rfl)

/-- Compatibility of `meixnerFermionHamPMap` with `meixnerFermionHam` on `fockCore`. -/
theorem meixnerFermionHamPMap_eq_meixnerFermionHam {n : ℕ} (β : ℝ) (c : Fin n → ℝ)
    [LinearOrder (Fin n → ℕ)] (ψ : fockCore (Fin n → ℕ)) :
    meixnerFermionHamPMap β c ⟨ψ.1, fockCore_le_meixnerFermionHamDomain β c ψ.2⟩ =
      (meixnerFermionHam β c ψ).1 := (rfl)

/-- Symmetry of the unbounded operator `meixnerFermionHamPMap` on `meixnerFermionHamDomain`. -/
theorem inner_meixnerFermionHamPMap_eq {n : ℕ} (β : ℝ) (c : Fin n → ℝ)
    [LinearOrder (Fin n → ℕ)] (ψ χ : meixnerFermionHamDomain β c) :
    ⟪meixnerFermionHamPMap β c ψ, χ.1⟫_ℝ = ⟪ψ.1, meixnerFermionHamPMap β c χ⟫_ℝ := by
  have h1 : HasSum (fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦
      meixnerHam β c p.1 p.2 *
        ⟪fockCreateCLM p.1 (fockAnnihilateCLM p.2 ψ.1), χ.1⟫_ℝ)
      ⟪meixnerFermionHamPMap β c ψ, χ.1⟫_ℝ := by
    have h1a := (hasSum_meixnerFermionHamApply β c ψ.2).map
      (InnerProductSpace.toDual ℝ (FockSpace (Fin n → ℕ)) χ.1)
      (InnerProductSpace.toDual ℝ (FockSpace (Fin n → ℕ)) χ.1).continuous
    rw [InnerProductSpace.toDual_apply_apply, real_inner_comm] at h1a
    refine h1a.congr_fun fun p ↦ ?_
    simp only [Function.comp_apply, InnerProductSpace.toDual_apply_apply,
      inner_smul_right, real_inner_comm]
  have h2_raw : HasSum (fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦
      meixnerHam β c p.1 p.2 *
        ⟪ψ.1, fockCreateCLM p.1 (fockAnnihilateCLM p.2 χ.1)⟫_ℝ)
      ⟪ψ.1, meixnerFermionHamPMap β c χ⟫_ℝ := by
    have h2a := (hasSum_meixnerFermionHamApply β c χ.2).map
      (InnerProductSpace.toDual ℝ (FockSpace (Fin n → ℕ)) ψ.1)
      (InnerProductSpace.toDual ℝ (FockSpace (Fin n → ℕ)) ψ.1).continuous
    rw [InnerProductSpace.toDual_apply_apply] at h2a
    refine h2a.congr_fun fun p ↦ ?_
    simp only [Function.comp_apply, InnerProductSpace.toDual_apply_apply, inner_smul_right]
  have h2 : HasSum (fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦
      meixnerHam β c p.1 p.2 *
        ⟪fockCreateCLM p.1 (fockAnnihilateCLM p.2 ψ.1), χ.1⟫_ℝ)
      ⟪ψ.1, meixnerFermionHamPMap β c χ⟫_ℝ := by
    have hsw := (Equiv.hasSum_iff (Equiv.prodComm (Fin n → ℕ) (Fin n → ℕ))).2 h2_raw
    refine hsw.congr_fun fun p ↦ ?_
    simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    rw [meixnerHam_symm β c p.2 p.1, ← fockAnnihilateCLM_adjoint p.2,
      ContinuousLinearMap.adjoint_inner_right, ← fockCreateCLM_adjoint p.1,
      ContinuousLinearMap.adjoint_inner_right]
  exact h1.unique h2

/-! ### 4. Diagonalization and Commutation Relations -/

private lemma meixnerFermionHamApply_zero {n : ℕ} (β : ℝ) (c : Fin n → ℝ)
    [LinearOrder (Fin n → ℕ)] :
    meixnerFermionHamApply β c 0 = 0 := by
  have hs := meixnerFermionHamApply_eq_finset_sum β c 0 ∅ fun y _ ↦ map_zero _
  rw [Finset.sum_empty] at hs
  rw [meixnerFermionHamApply_def, hs.tsum_eq]

private lemma hasSum_meixnerFermionHam_diag_single {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (hc_inj : Function.Injective c)
    (hc_sum : ∑ i, c i < 1) [LinearOrder (Fin n → ℕ)] (s : Finset (Fin n → ℕ)) :
    HasSum (fun m : Fin n → ℕ ↦
        meixnerEnergy hc hc_inj m •
          meixnerModeCreate β c hc hc_inj m
            (meixnerModeAnnihilate β c hc hc_inj m (lp.single 2 s (1 : ℝ))))
      (meixnerFermionHamApply β c (lp.single 2 s (1 : ℝ))) := by
  rw [meixnerFermionHam_single]
  have hxy : ∀ y ∈ s, HasSum (fun m : Fin n → ℕ ↦
      meixnerEnergy hc hc_inj m •
        meixnerModeCreate β c hc hc_inj m
          (meixnerPhi β c hc hc_inj m y • fockAnnihilateCLM y (lp.single 2 s (1 : ℝ))))
      (∑ x ∈ meixnerNeighbors y,
        meixnerHam β c x y • fockCreateCLM x (fockAnnihilateCLM y (lp.single 2 s (1 : ℝ)))) := by
    intro y _
    let φy : FockSpace (Fin n → ℕ) := fockAnnihilateCLM y (lp.single 2 s (1 : ℝ))
    have hx : ∀ x ∈ meixnerNeighbors y, HasSum (fun m : Fin n → ℕ ↦
        (meixnerHam β c x y * meixnerPhi β c hc hc_inj m x) •
          meixnerModeCreate β c hc hc_inj m φy)
        (meixnerHam β c x y • fockCreateCLM x φy) := by
      intro x _
      have hinv : HasSum (fun m : Fin n → ℕ ↦
          meixnerPhi β c hc hc_inj m x • meixnerModeCreate β c hc hc_inj m φy)
          (fockCreateCLM x φy) := by
        refine (hasSum_apply_fock φy
          (hasSum_meixnerModeCreate_inversion hβ hc hc_inj hc_sum x)).congr_fun fun m ↦ ?_
        simp
      refine (hasSum_smul_fock (meixnerHam β c x y) hinv).congr_fun fun m ↦ ?_
      rw [smul_smul]
    have hsumx := hasSum_sum hx
    refine hsumx.congr_fun fun m ↦ ?_
    simp_rw [← Finset.sum_smul]
    have heig : ∑ x ∈ meixnerNeighbors y,
        meixnerHam β c x y * meixnerPhi β c hc hc_inj m x =
        meixnerEnergy hc hc_inj m * meixnerPhi β c hc hc_inj m y := by
      simp_rw [meixnerHam_symm β c _ y]
      exact meixnerHam_phi_eig_finset hβ hc hc_inj y m
    rw [heig, map_smul, smul_smul]
  have hsumy := hasSum_sum hxy
  refine hsumy.congr_fun fun m ↦ ?_
  simp_rw [← Finset.smul_sum, ← map_sum,
    ← meixnerModeAnnihilate_single hβ hc hc_inj hc_sum m s 1]

/-- Diagonalization of `meixnerFermionHam` on `fockCore` in momentum-space modes. -/
theorem hasSum_meixnerFermionHam_diag {n : ℕ} {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hc_inj : Function.Injective c) (hc_sum : ∑ i, c i < 1)
    [LinearOrder (Fin n → ℕ)] (ψ : fockCore (Fin n → ℕ)) :
    HasSum (fun m : Fin n → ℕ ↦
        meixnerEnergy hc hc_inj m •
          meixnerModeCreate β c hc hc_inj m (meixnerModeAnnihilate β c hc hc_inj m ψ.1))
      (meixnerFermionHam β c ψ).1 := by
  rw [meixnerFermionHam_def]
  have hmem : ∀ {φ : FockSpace (Fin n → ℕ)}, φ ∈ fockCore (Fin n → ℕ) →
      HasSum (fun m : Fin n → ℕ ↦
          meixnerEnergy hc hc_inj m •
            meixnerModeCreate β c hc hc_inj m (meixnerModeAnnihilate β c hc hc_inj m φ))
        (meixnerFermionHamApply β c φ) := by
    intro φ hφ
    refine fockCore_induction
      (motive := fun φ ↦ HasSum (fun m : Fin n → ℕ ↦
          meixnerEnergy hc hc_inj m •
            meixnerModeCreate β c hc hc_inj m (meixnerModeAnnihilate β c hc hc_inj m φ))
        (meixnerFermionHamApply β c φ))
      (fun s ↦ hasSum_meixnerFermionHam_diag_single hβ hc hc_inj hc_sum s)
      (by simp only [map_zero, smul_zero, meixnerFermionHamApply_zero]; exact hasSum_zero)
      (fun ξ₁ ξ₂ h₁ h₂ ih₁ ih₂ ↦ ?_) (fun r ξ h ih ↦ ?_) hφ
    · rw [meixnerFermionHamApply_add β c h₁ h₂]
      refine (ih₁.add ih₂).congr_fun fun m ↦ ?_
      simp only [map_add, smul_add]
    · rw [meixnerFermionHamApply_smul β c r h]
      refine (hasSum_smul_fock r ih).congr_fun fun m ↦ ?_
      rw [map_smul, map_smul, smul_comm r]
  exact hmem ψ.2

/-- Momentum-space annihilators preserve the algebraic core `fockCore (Fin n → ℕ)`. -/
theorem meixnerModeAnnihilate_mem_fockCore {n : ℕ} {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hc_inj : Function.Injective c) (hc_sum : ∑ i, c i < 1)
    [LinearOrder (Fin n → ℕ)] (m : Fin n → ℕ) {ψ : FockSpace (Fin n → ℕ)}
    (hψ : ψ ∈ fockCore (Fin n → ℕ)) :
    meixnerModeAnnihilate β c hc hc_inj m ψ ∈ fockCore (Fin n → ℕ) := by
  refine fockCore_induction
    (motive := fun ψ ↦ meixnerModeAnnihilate β c hc hc_inj m ψ ∈ fockCore (Fin n → ℕ))
    (fun s ↦ ?_) (by simp)
    (fun ξ₁ ξ₂ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
    (fun r ξ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h) hψ
  rw [meixnerModeAnnihilate_single hβ hc hc_inj hc_sum m s 1]
  refine Submodule.sum_mem _ fun y _ ↦
    Submodule.smul_mem _ _ (fockAnnihilateCLM_mem_fockCore y (mem_fockCore_single s 1))

/-- Exact commutator `[H_f, ĉ_m] = -E(m) ĉ_m` on `fockCore (Fin n → ℕ)`. -/
theorem meixnerFermionHam_comm_annihilate {n : ℕ} {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hc_inj : Function.Injective c) (hc_sum : ∑ i, c i < 1)
    [LinearOrder (Fin n → ℕ)] (m : Fin n → ℕ) (ψ : fockCore (Fin n → ℕ)) :
    (meixnerFermionHam β c
        ⟨meixnerModeAnnihilate β c hc hc_inj m ψ.1,
          meixnerModeAnnihilate_mem_fockCore hβ hc hc_inj hc_sum m ψ.2⟩).1 -
      meixnerModeAnnihilate β c hc hc_inj m (meixnerFermionHam β c ψ).1 =
      -(meixnerEnergy hc hc_inj m) • meixnerModeAnnihilate β c hc hc_inj m ψ.1 := by
  let A := meixnerModeAnnihilate β c hc hc_inj
  let C := meixnerModeCreate β c hc hc_inj
  let E := meixnerEnergy hc hc_inj
  have h1 := hasSum_meixnerFermionHam_diag hβ hc hc_inj hc_sum
    ⟨A m ψ.1, meixnerModeAnnihilate_mem_fockCore hβ hc hc_inj hc_sum m ψ.2⟩
  have h2 := (hasSum_meixnerFermionHam_diag hβ hc hc_inj hc_sum ψ).map (A m) (A m).continuous
  have hsub := h1.sub h2
  have hcar := isCarFamily_meixnerMode hβ hc hc_inj hc_sum
  have hterm : ∀ m' : Fin n → ℕ,
      E m' • C m' (A m' (A m ψ.1)) - A m (E m' • C m' (A m' ψ.1)) =
        if m' = m then -(E m) • A m ψ.1 else 0 := by
    intro m'
    rw [map_smul, ← smul_sub]
    have haa : A m' (A m ψ.1) = -(A m (A m' ψ.1)) := by
      have h0 := DFunLike.congr_fun (hcar.anticomm_annihilate m' m) ψ.1
      simp only [add_apply, mul_apply_eq_comp, zero_apply] at h0
      exact eq_neg_of_add_eq_zero_left h0
    have hca : C m' (A m (A m' ψ.1)) + A m (C m' (A m' ψ.1)) =
        (if m = m' then (1 : FockSpace (Fin n → ℕ) →L[ℝ] FockSpace (Fin n → ℕ)) else 0)
          (A m' ψ.1) := by
      have h0 := DFunLike.congr_fun (hcar.anticomm_create_annihilate m m') (A m' ψ.1)
      simpa only [add_apply, mul_apply_eq_comp, add_comm] using h0
    have hdiff : C m' (A m' (A m ψ.1)) - A m (C m' (A m' ψ.1)) =
        -((if m = m' then (1 : FockSpace (Fin n → ℕ) →L[ℝ] FockSpace (Fin n → ℕ)) else 0)
          (A m' ψ.1)) := by
      rw [haa, map_neg, sub_eq_add_neg, ← neg_add, hca]
    rw [hdiff]
    by_cases hmm' : m' = m
    · subst hmm'
      simp [neg_smul, one_apply_eq_self]
    · simp [hmm', Ne.symm hmm', zero_apply]
  have hsingle : HasSum (fun m' : Fin n → ℕ ↦
      if m' = m then -(E m) • A m ψ.1 else 0) (-(E m) • A m ψ.1) :=
    hasSum_ite_eq m (-(E m) • A m ψ.1)
  refine (hsub.congr_fun fun m' ↦ ?_).unique hsingle
  change (if m' = m then -(E m) • A m ψ.1 else 0) =
    E m' • C m' (A m' (A m ψ.1)) - A m (E m' • C m' (A m' ψ.1))
  exact (hterm m').symm

/-- Weak creation commutator `⟪H_f ψ, ĉ_m† χ⟫ - ⟪ĉ_m ψ, H_f χ⟫ = E(m) ⟪ψ, ĉ_m† χ⟫`
on `fockCore (Fin n → ℕ)`. -/
theorem inner_meixnerFermionHam_comm_create {n : ℕ} {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hc_inj : Function.Injective c) (hc_sum : ∑ i, c i < 1)
    [LinearOrder (Fin n → ℕ)] (m : Fin n → ℕ) (ψ χ : fockCore (Fin n → ℕ)) :
    ⟪(meixnerFermionHam β c ψ).1, meixnerModeCreate β c hc hc_inj m χ.1⟫_ℝ -
        ⟪meixnerModeAnnihilate β c hc hc_inj m ψ.1, (meixnerFermionHam β c χ).1⟫_ℝ =
      meixnerEnergy hc hc_inj m * ⟪ψ.1, meixnerModeCreate β c hc hc_inj m χ.1⟫_ℝ := by
  have hcomm := meixnerFermionHam_comm_annihilate hβ hc hc_inj hc_sum m ψ
  have hAψ_eq :
      ⟪meixnerModeAnnihilate β c hc hc_inj m ψ.1, (meixnerFermionHam β c χ).1⟫_ℝ =
        ⟪(meixnerFermionHam β c
            ⟨meixnerModeAnnihilate β c hc hc_inj m ψ.1,
              meixnerModeAnnihilate_mem_fockCore hβ hc hc_inj hc_sum m ψ.2⟩).1,
          χ.1⟫_ℝ :=
    (inner_meixnerFermionHam_eq β c
      ⟨meixnerModeAnnihilate β c hc hc_inj m ψ.1,
        meixnerModeAnnihilate_mem_fockCore hβ hc hc_inj hc_sum m ψ.2⟩ χ).symm
  have hleft :
      ⟪(meixnerFermionHam β c ψ).1, meixnerModeCreate β c hc hc_inj m χ.1⟫_ℝ =
        ⟪meixnerModeAnnihilate β c hc hc_inj m (meixnerFermionHam β c ψ).1, χ.1⟫_ℝ := by
    rw [← meixnerModeCreate_adjoint hβ hc hc_inj hc_sum m,
      ContinuousLinearMap.adjoint_inner_left]
  have hright :
      ⟪ψ.1, meixnerModeCreate β c hc hc_inj m χ.1⟫_ℝ =
        ⟪meixnerModeAnnihilate β c hc hc_inj m ψ.1, χ.1⟫_ℝ := by
    rw [← meixnerModeCreate_adjoint hβ hc hc_inj hc_sum m,
      ContinuousLinearMap.adjoint_inner_left]
  rw [hleft, hAψ_eq, hright, ← inner_sub_left]
  have hneg : meixnerModeAnnihilate β c hc hc_inj m (meixnerFermionHam β c ψ).1 -
      (meixnerFermionHam β c
        ⟨meixnerModeAnnihilate β c hc hc_inj m ψ.1,
          meixnerModeAnnihilate_mem_fockCore hβ hc hc_inj hc_sum m ψ.2⟩).1 =
      meixnerEnergy hc hc_inj m • meixnerModeAnnihilate β c hc hc_inj m ψ.1 := by
    rw [← neg_sub, hcomm, neg_smul, neg_neg]
  rw [hneg, inner_smul_left, RCLike.conj_to_real]

private lemma fockCLM_anticomm_create_annihilate_pi {I : Type*} [LinearOrder I]
    (z x : I) (φ : FockSpace I) :
    fockAnnihilateCLM z (fockCreateCLM x φ) + fockCreateCLM x (fockAnnihilateCLM z φ) =
      if z = x then φ else 0 := by
  have h := DFunLike.congr_fun
    ((isCarFamily_fockCLM (I := I)).anticomm_create_annihilate z x) φ
  simp only [add_apply, mul_apply_eq_comp] at h
  by_cases hzx : z = x
  · subst hzx
    simp only [↓reduceIte, one_apply_eq_self] at h ⊢
    exact h
  · simp only [hzx, ↓reduceIte, zero_apply] at h ⊢
    exact h

private lemma fockCLM_anticomm_create_pi {I : Type*} [LinearOrder I]
    (y x : I) (φ : FockSpace I) :
    fockCreateCLM y (fockCreateCLM x φ) + fockCreateCLM x (fockCreateCLM y φ) = 0 := by
  have h := DFunLike.congr_fun
    ((isCarFamily_fockCLM (I := I)).anticomm_create y x) φ
  simpa only [add_apply, mul_apply_eq_comp, zero_apply] using h

private lemma meixnerFermionHam_comm_fockCreateCLM_single {n : ℕ} (β : ℝ) (c : Fin n → ℝ)
    [LinearOrder (Fin n → ℕ)] (x : Fin n → ℕ) (ψ : fockCore (Fin n → ℕ)) :
    (meixnerFermionHam β c ⟨fockCreateCLM x ψ.1, fockCreateCLM_mem_fockCore x ψ.2⟩).1 -
      fockCreateCLM x (meixnerFermionHam β c ψ).1 =
      ∑ y ∈ meixnerNeighbors x, meixnerHam β c y x • fockCreateCLM y ψ.1 := by
  obtain ⟨S, hS⟩ := exists_finset_fockAnnihilate_eq_zero ψ.2
  let T : Finset (Fin n → ℕ) := insert x S
  have hT1 : ∀ z ∉ T, fockAnnihilateCLM z ψ.1 = 0 := fun z hz ↦
    hS z (fun hzs ↦ hz (Finset.mem_insert_of_mem hzs))
  have hT2 : ∀ z ∉ T, fockAnnihilateCLM z (fockCreateCLM x ψ.1) = 0 := by
    intro z hz
    have hzx : z ≠ x := fun h ↦ hz (h ▸ Finset.mem_insert_self x S)
    have hcar := fockCLM_anticomm_create_annihilate_pi z x ψ.1
    rw [ite_eq_right hzx, hT1 z hz, map_zero, add_zero] at hcar
    exact hcar
  have hs1 := meixnerFermionHamApply_eq_finset_sum β c ψ.1 T hT1
  have hs2 := meixnerFermionHamApply_eq_finset_sum β c (fockCreateCLM x ψ.1) T hT2
  rw [meixnerFermionHam_def, meixnerFermionHam_def, meixnerFermionHamApply_def,
    meixnerFermionHamApply_def, hs1.tsum_eq, hs2.tsum_eq, map_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ z ∈ T,
      (∑ y ∈ meixnerNeighbors z,
          meixnerHam β c y z • fockCreateCLM y (fockAnnihilateCLM z (fockCreateCLM x ψ.1))) -
        fockCreateCLM x (∑ y ∈ meixnerNeighbors z,
          meixnerHam β c y z • fockCreateCLM y (fockAnnihilateCLM z ψ.1)) =
      if z = x then ∑ y ∈ meixnerNeighbors x, meixnerHam β c y x • fockCreateCLM y ψ.1 else 0 := by
    intro z _
    rw [map_sum, ← Finset.sum_sub_distrib]
    have hinner : ∀ y ∈ meixnerNeighbors z,
        meixnerHam β c y z • fockCreateCLM y (fockAnnihilateCLM z (fockCreateCLM x ψ.1)) -
          fockCreateCLM x (meixnerHam β c y z • fockCreateCLM y (fockAnnihilateCLM z ψ.1)) =
        if z = x then meixnerHam β c y z • fockCreateCLM y ψ.1 else 0 := by
      intro y _
      rw [map_smul, ← smul_sub]
      have hc1 := fockCLM_anticomm_create_annihilate_pi z x ψ.1
      have hc2 := fockCLM_anticomm_create_pi y x (fockAnnihilateCLM z ψ.1)
      have hcomm : fockCreateCLM y (fockAnnihilateCLM z (fockCreateCLM x ψ.1)) -
          fockCreateCLM x (fockCreateCLM y (fockAnnihilateCLM z ψ.1)) =
          if z = x then fockCreateCLM y ψ.1 else 0 := by
        have hcc : fockCreateCLM y (fockCreateCLM x (fockAnnihilateCLM z ψ.1)) =
            -(fockCreateCLM x (fockCreateCLM y (fockAnnihilateCLM z ψ.1))) :=
          eq_neg_of_add_eq_zero_left hc2
        by_cases hzx : z = x
        · subst hzx
          have h1 : fockAnnihilateCLM z (fockCreateCLM z ψ.1) =
              ψ.1 - fockCreateCLM z (fockAnnihilateCLM z ψ.1) := by
            rw [ite_eq_left rfl] at hc1
            exact eq_sub_of_add_eq hc1
          rw [h1, map_sub, hcc, sub_neg_eq_add, add_sub_cancel_right, ite_eq_left rfl]
        · have h0 : fockAnnihilateCLM z (fockCreateCLM x ψ.1) =
              -(fockCreateCLM x (fockAnnihilateCLM z ψ.1)) := by
            rw [ite_eq_right hzx] at hc1
            exact eq_neg_of_add_eq_zero_left hc1
          rw [h0, map_neg, hcc, neg_neg, sub_self, ite_eq_right hzx]
      rw [hcomm]
      by_cases hzx : z = x
      · subst hzx; simp
      · simp [hzx]
    rw [Finset.sum_congr rfl hinner]
    by_cases hzx : z = x
    · subst hzx; simp
    · simp [hzx]
  rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single_of_mem x (Finset.mem_insert_self x S)]
  · simp
  · intro z _ hzx; simp [hzx]

private lemma abs_meixnerHam_le {n : ℕ} {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Fin n → ℕ,
      |meixnerHam β c x y| ≤ C * (1 + ∑ i, (x i : ℝ)) := by
  let D : ℝ := ∑ j : Fin n, (c j)⁻¹
  let M : ℝ := β + 1 + D
  have hD : 0 ≤ D := Finset.sum_nonneg fun j _ ↦ inv_nonneg.2 (hc j).le
  have hM : 0 ≤ M := by positivity
  refine ⟨3 * (n : ℝ) * M, by positivity, fun x y ↦ ?_⟩
  let S : ℝ := 1 + ∑ i, (x i : ℝ)
  have hS1 : 1 ≤ S := by
    have : 0 ≤ ∑ i : Fin n, (x i : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    linarith
  have hS0 : 0 ≤ S := by positivity
  have hB : 0 ≤ meixnerBirth β x ∧ meixnerBirth β x ≤ (β + 1) * S := by
    rw [meixnerBirth_def]
    refine ⟨by positivity, ?_⟩
    have hxS : ∑ i, (x i : ℝ) ≤ S := by dsimp [S]; linarith
    have hβS : β ≤ β * S := le_mul_of_one_le_right hβ.le hS1
    linarith
  have hBdn : ∀ j : Fin n, 0 ≤ meixnerBirth β (latticeStepDown x j) ∧
      meixnerBirth β (latticeStepDown x j) ≤ (β + 1) * S := fun j ↦ by
    rw [meixnerBirth_def]
    refine ⟨by positivity, ?_⟩
    have hsum_le : ∑ i, (latticeStepDown x j i : ℝ) ≤ ∑ i, (x i : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact_mod_cast (by by_cases hij : i = j <;> simp [latticeStepDown_apply, hij] :
        latticeStepDown x j i ≤ x i)
    linarith [hB.2, meixnerBirth_def β x]
  have hDx : ∀ j : Fin n, 0 ≤ meixnerDeath c j x ∧ meixnerDeath c j x ≤ D * S := fun j ↦ by
    rw [meixnerDeath_def]
    have hcj : 0 ≤ (c j)⁻¹ := inv_nonneg.2 (hc j).le
    have hcjD : (c j)⁻¹ ≤ D :=
      Finset.single_le_sum (fun l _ ↦ inv_nonneg.2 (hc l).le) (Finset.mem_univ j)
    have hxj : (x j : ℝ) ≤ S := by
      have := Finset.single_le_sum (f := fun l ↦ (x l : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ j)
      dsimp [S]
      linarith
    exact ⟨mul_nonneg hcj (Nat.cast_nonneg _), mul_le_mul hcjD hxj (Nat.cast_nonneg _) hD⟩
  have hDup : ∀ j : Fin n,
      0 ≤ meixnerDeath c j (latticeStepUp x j) ∧
        meixnerDeath c j (latticeStepUp x j) ≤ D * S := fun j ↦ by
    rw [meixnerDeath_def, latticeStepUp_self]
    have hcj : 0 ≤ (c j)⁻¹ := inv_nonneg.2 (hc j).le
    have hcjD : (c j)⁻¹ ≤ D :=
      Finset.single_le_sum (fun l _ ↦ inv_nonneg.2 (hc l).le) (Finset.mem_univ j)
    have hxj : ((x j + 1 : ℕ) : ℝ) ≤ S := by
      have := Finset.single_le_sum (f := fun l ↦ (x l : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ j)
      push_cast
      dsimp [S]
      linarith
    exact ⟨mul_nonneg hcj (Nat.cast_nonneg _), mul_le_mul hcjD hxj (Nat.cast_nonneg _) hD⟩
  have hsqrt_le : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → Real.sqrt (a * b) ≤ a + b := by
    intro a b ha hb
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [mul_nonneg ha hb]
  rw [meixnerHam_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm_le : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      |(if x = y then meixnerBirth β x + meixnerDeath c j x else 0) -
        (if latticeStepUp x j = y then
          Real.sqrt (meixnerBirth β x * meixnerDeath c j (latticeStepUp x j)) else 0) -
        (if 0 < x j then
          if latticeStepDown x j = y then
            Real.sqrt (meixnerBirth β (latticeStepDown x j) * meixnerDeath c j x) else 0
        else 0)| ≤ 3 * (M * S) := by
    intro j _
    let t1 := if x = y then meixnerBirth β x + meixnerDeath c j x else 0
    let t2 := if latticeStepUp x j = y then
      Real.sqrt (meixnerBirth β x * meixnerDeath c j (latticeStepUp x j)) else 0
    let t3 := if 0 < x j then
      if latticeStepDown x j = y then
        Real.sqrt (meixnerBirth β (latticeStepDown x j) * meixnerDeath c j x) else 0
      else 0
    have h1 : |t1| ≤ M * S := by
      dsimp [t1]; split_ifs
      · rw [abs_of_nonneg (add_nonneg hB.1 (hDx j).1)]
        dsimp [M]; linarith [hB.2, (hDx j).2]
      · simp only [abs_zero]; positivity
    have h2 : |t2| ≤ M * S := by
      dsimp [t2]; split_ifs
      · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        refine (hsqrt_le hB.1 (hDup j).1).trans ?_
        dsimp [M]; linarith [hB.2, (hDup j).2]
      · simp only [abs_zero]; positivity
    have h3 : |t3| ≤ M * S := by
      dsimp [t3]; split_ifs
      · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        refine (hsqrt_le (hBdn j).1 (hDx j).1).trans ?_
        dsimp [M]; linarith [(hBdn j).2, (hDx j).2]
      · simp only [abs_zero]; positivity
      · simp only [abs_zero]; positivity
    change |t1 - t2 - t3| ≤ 3 * (M * S)
    calc
      |t1 - t2 - t3| ≤ |t1 - t2| + |t3| := abs_sub _ _
      _ ≤ (|t1| + |t2|) + |t3| := add_le_add (abs_sub _ _) le_rfl
      _ ≤ M * S + M * S + M * S := add_le_add (add_le_add h1 h2) h3
      _ = 3 * (M * S) := by ring
  calc
    ∑ j : Fin n, |_| ≤ ∑ _j : Fin n, 3 * (M * S) := Finset.sum_le_sum hterm_le
    _ = 3 * (n : ℝ) * M * S := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private lemma summable_graph_ite {α : Type*} [DecidableEq α] (step : α → α) {g : α → ℝ}
    (hg : Summable g) :
    Summable fun p : α × α ↦ if p.2 = step p.1 then g p.1 else 0 := by
  let emb : α → α × α := fun x ↦ (x, step x)
  have hemb : Function.Injective emb := fun _ _ h ↦ (Prod.ext_iff.1 h).1
  have hg' : Summable ((fun p : α × α ↦ if p.2 = step p.1 then g p.1 else 0) ∘ emb) := by
    refine hg.congr fun x ↦ ?_
    simp [emb]
  refine (hemb.summable_iff (f := fun p : α × α ↦ if p.2 = step p.1 then g p.1 else 0)
    fun p hp ↦ ?_).1 hg'
  have hne : p.2 ≠ step p.1 := fun h ↦ hp ⟨p.1, Prod.ext rfl h.symm⟩
  simp [hne]

private lemma summable_norm_meixnerNeighbors_bound {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (F : (Fin n → ℕ) × (Fin n → ℕ) → E) (g : (Fin n → ℕ) → ℝ) (hg : Summable g)
    (hg0 : ∀ x, 0 ≤ g x)
    (hzero : ∀ x y, y ∉ meixnerNeighbors x → F (x, y) = 0)
    (hbound : ∀ x y, ‖F (x, y)‖ ≤ g x) :
    Summable fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦ ‖F p‖ := by
  let D : (Fin n → ℕ) × (Fin n → ℕ) → ℝ := fun p ↦
    (if p.2 = p.1 then g p.1 else 0) +
      (∑ j : Fin n, if p.2 = latticeStepUp p.1 j then g p.1 else 0) +
      (∑ j : Fin n, if p.2 = latticeStepDown p.1 j then g p.1 else 0)
  have hD_sum : Summable D :=
    ((summable_graph_ite id hg).add
      (summable_sum fun j _ ↦ summable_graph_ite (fun x ↦ latticeStepUp x j) hg)).add
      (summable_sum fun j _ ↦ summable_graph_ite (fun x ↦ latticeStepDown x j) hg)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hD_sum
  have h0 : ∀ p : (Fin n → ℕ) × (Fin n → ℕ),
      0 ≤ if p.2 = p.1 then g p.1 else 0 := fun p ↦ by
    split_ifs <;> [exact hg0 p.1; exact le_rfl]
  have h1 : ∀ p : (Fin n → ℕ) × (Fin n → ℕ),
      0 ≤ ∑ l : Fin n, if p.2 = latticeStepUp p.1 l then g p.1 else 0 := fun p ↦
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact hg0 p.1; exact le_rfl]
  have h2 : ∀ p : (Fin n → ℕ) × (Fin n → ℕ),
      0 ≤ ∑ l : Fin n, if p.2 = latticeStepDown p.1 l then g p.1 else 0 := fun p ↦
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact hg0 p.1; exact le_rfl]
  by_cases hmem : p.2 ∈ meixnerNeighbors p.1
  · refine (hbound p.1 p.2).trans ?_
    rw [meixnerNeighbors_def, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_image] at hmem
    dsimp [D]
    rcases hmem with hself | ⟨⟨j, _, hup⟩ | ⟨j, _, hdn⟩⟩
    · have : (if p.2 = p.1 then g p.1 else 0) = g p.1 := ite_eq_left hself
      linarith [h1 p, h2 p]
    · have hj := Finset.single_le_sum (f := fun l : Fin n ↦
          if p.2 = latticeStepUp p.1 l then g p.1 else 0)
        (fun _ _ ↦ by split_ifs <;> [exact hg0 p.1; exact le_rfl]) (Finset.mem_univ j)
      rw [ite_eq_left hup.symm] at hj
      linarith [h0 p, h2 p]
    · have hj := Finset.single_le_sum (f := fun l : Fin n ↦
          if p.2 = latticeStepDown p.1 l then g p.1 else 0)
        (fun _ _ ↦ by split_ifs <;> [exact hg0 p.1; exact le_rfl]) (Finset.mem_univ j)
      rw [ite_eq_left hdn.symm] at hj
      linarith [h0 p, h1 p]
  · rw [hzero p.1 p.2 hmem, norm_zero]
    exact add_nonneg (add_nonneg (h0 p) (h1 p)) (h2 p)

/-- Strong core-approximant creation commutator
`∑' x, φ_m(x) • (H_f (c_x† ψ) - c_x† (H_f ψ)) = E(m) • ĉ_m† ψ` on `fockCore`. -/
theorem hasSum_meixnerFermionHam_comm_create {n : ℕ} {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hc_inj : Function.Injective c) (hc_sum : ∑ i, c i < 1)
    [LinearOrder (Fin n → ℕ)] (m : Fin n → ℕ) (ψ : fockCore (Fin n → ℕ)) :
    HasSum (fun x : Fin n → ℕ ↦
        meixnerPhi β c hc hc_inj m x •
          ((meixnerFermionHam β c ⟨fockCreateCLM x ψ.1, fockCreateCLM_mem_fockCore x ψ.2⟩).1 -
            fockCreateCLM x (meixnerFermionHam β c ψ).1))
      (meixnerEnergy hc hc_inj m • meixnerModeCreate β c hc hc_inj m ψ.1) := by
  let F : (Fin n → ℕ) → (Fin n → ℕ) → FockSpace (Fin n → ℕ) := fun x y ↦
    (meixnerPhi β c hc hc_inj m x * meixnerHam β c y x) • fockCreateCLM y ψ.1
  obtain ⟨C, hC, hH_le⟩ := abs_meixnerHam_le (n := n) hβ hc
  let g : (Fin n → ℕ) → ℝ := fun x ↦
    (C * ‖ψ.1‖) * ((1 + ∑ i, (x i : ℝ)) ^ 1 * |meixnerPhi β c hc hc_inj m x|)
  have hg_sum : Summable g :=
    (summable_abs_one_add_sum_pow_mul_meixnerPhi_row hβ hc hc_inj hc_sum m 1).mul_left
      (C * ‖ψ.1‖)
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ by
    dsimp [g]
    have hsum_nn : 0 ≤ ∑ i, (x i : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    positivity
  have hF_norm_le : ∀ x y, ‖F x y‖ ≤ g x := fun x y ↦ by
    dsimp [F, g]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, pow_one]
    have hcreate : ‖fockCreateCLM y ψ.1‖ ≤ ‖ψ.1‖ := by
      simpa using (fockCreateCLM y).le_opNorm ψ.1 |>.trans
        (mul_le_of_le_one_left (norm_nonneg ψ.1) (norm_fockCreateCLM_le y))
    have hHyx : |meixnerHam β c y x| ≤ C * (1 + ∑ i, (x i : ℝ)) := by
      rw [meixnerHam_symm]; exact hH_le x y
    calc
      |meixnerPhi β c hc hc_inj m x| * |meixnerHam β c y x| * ‖fockCreateCLM y ψ.1‖
        ≤ |meixnerPhi β c hc hc_inj m x| * (C * (1 + ∑ i, (x i : ℝ))) * ‖ψ.1‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hHyx (abs_nonneg _)) hcreate
            (norm_nonneg _) (by positivity)
      _ = (C * ‖ψ.1‖) * ((1 + ∑ i, (x i : ℝ)) * |meixnerPhi β c hc hc_inj m x|) := by ring
  have hprod_norm : Summable fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦ ‖F p.1 p.2‖ :=
    summable_norm_meixnerNeighbors_bound (fun p ↦ F p.1 p.2) g hg_sum hg_nonneg
      (fun x y hmem ↦ by
        dsimp [F]
        rw [meixnerHam_eq_zero_of_not_mem_meixnerNeighbors β c hmem, mul_zero, zero_smul])
      hF_norm_le
  have hprod : Summable (fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦ F p.1 p.2) :=
    Summable.of_norm hprod_norm
  have hrow : ∀ x : Fin n → ℕ, HasSum (fun y ↦ F x y)
      (meixnerPhi β c hc hc_inj m x •
        ((meixnerFermionHam β c ⟨fockCreateCLM x ψ.1, fockCreateCLM_mem_fockCore x ψ.2⟩).1 -
          fockCreateCLM x (meixnerFermionHam β c ψ).1)) := by
    intro x
    rw [meixnerFermionHam_comm_fockCreateCLM_single β c x ψ, Finset.smul_sum]
    refine (hasSum_sum_of_ne_finset_zero (s := meixnerNeighbors x)
      (f := fun y ↦ meixnerPhi β c hc hc_inj m x •
        (meixnerHam β c y x • fockCreateCLM y ψ.1)) fun y hy ↦ ?_).congr_fun
      fun y ↦ ?_
    · rw [meixnerHam_eq_zero_of_not_mem_meixnerNeighbors β c hy, zero_smul, smul_zero]
    · dsimp [F]; rw [smul_smul]
  have hcol : ∀ y : Fin n → ℕ, HasSum (fun x ↦ F x y)
      (meixnerEnergy hc hc_inj m • (meixnerPhi β c hc hc_inj m y • fockCreateCLM y ψ.1)) := by
    intro y
    have hsum : HasSum (fun x ↦ F x y) (∑ x ∈ meixnerNeighbors y, F x y) := by
      refine hasSum_sum_of_ne_finset_zero fun x hx ↦ ?_
      dsimp [F]
      rw [meixnerHam_eq_zero_of_snd_not_mem_meixnerNeighbors β c hx, mul_zero, zero_smul]
    have hval : ∑ x ∈ meixnerNeighbors y, F x y =
        meixnerEnergy hc hc_inj m • (meixnerPhi β c hc hc_inj m y • fockCreateCLM y ψ.1) := by
      dsimp [F]
      have heig : ∑ x ∈ meixnerNeighbors y,
          (meixnerPhi β c hc hc_inj m x * meixnerHam β c y x) • fockCreateCLM y ψ.1 =
          (∑ x ∈ meixnerNeighbors y,
            meixnerHam β c y x * meixnerPhi β c hc hc_inj m x) • fockCreateCLM y ψ.1 := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [mul_comm]
      rw [heig, meixnerHam_phi_eig_finset hβ hc hc_inj y m, smul_smul]
    rwa [hval] at hsum
  have hprod_y : HasSum (fun y ↦
      meixnerEnergy hc hc_inj m • (meixnerPhi β c hc hc_inj m y • fockCreateCLM y ψ.1))
      (meixnerEnergy hc hc_inj m • meixnerModeCreate β c hc hc_inj m ψ.1) := by
    have hc_y : HasSum (fun y ↦ meixnerPhi β c hc hc_inj m y • fockCreateCLM y ψ.1)
        (meixnerModeCreate β c hc hc_inj m ψ.1) := by
      refine (hasSum_apply_fock ψ.1
        (hasSum_meixnerModeCreate hβ hc hc_inj hc_sum m)).congr_fun fun y ↦ ?_
      simp
    exact hasSum_smul_fock (meixnerEnergy hc hc_inj m) hc_y
  have hsw := (Equiv.hasSum_iff (Equiv.prodComm (Fin n → ℕ) (Fin n → ℕ))).2 hprod.hasSum
  have hfib_y : HasSum (fun y ↦
      meixnerEnergy hc hc_inj m • (meixnerPhi β c hc hc_inj m y • fockCreateCLM y ψ.1))
      (∑' p : (Fin n → ℕ) × (Fin n → ℕ), F p.1 p.2) :=
    hsw.prod_fiberwise hcol
  have heq_target : ∑' p : (Fin n → ℕ) × (Fin n → ℕ), F p.1 p.2 =
      meixnerEnergy hc hc_inj m • meixnerModeCreate β c hc hc_inj m ψ.1 :=
    hfib_y.unique hprod_y
  rw [← heq_target]
  exact hprod.hasSum.prod_fiberwise hrow

/-- Anticommutation of `fockAnnihilateCLM y` with `meixnerModeCreate m`:
`c_y (ĉ_m† ψ) = φ_m(y) ψ - ĉ_m† (c_y ψ)`. -/
theorem fockAnnihilateCLM_meixnerModeCreate {n : ℕ} {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hc_inj : Function.Injective c) (hc_sum : ∑ i, c i < 1)
    [LinearOrder (Fin n → ℕ)] (y m : Fin n → ℕ) (ψ : FockSpace (Fin n → ℕ)) :
    fockAnnihilateCLM y (meixnerModeCreate β c hc hc_inj m ψ) =
      meixnerPhi β c hc hc_inj m y • ψ -
        meixnerModeCreate β c hc hc_inj m (fockAnnihilateCLM y ψ) := by
  have hcm : HasSum (fun z : Fin n → ℕ ↦ meixnerPhi β c hc hc_inj m z • fockCreateCLM z ψ)
      (meixnerModeCreate β c hc hc_inj m ψ) := by
    refine (hasSum_apply_fock ψ
      (hasSum_meixnerModeCreate hβ hc hc_inj hc_sum m)).congr_fun fun z ↦ ?_
    simp
  have h1 : HasSum (fun z : Fin n → ℕ ↦
      meixnerPhi β c hc hc_inj m z • fockAnnihilateCLM y (fockCreateCLM z ψ))
      (fockAnnihilateCLM y (meixnerModeCreate β c hc hc_inj m ψ)) := by
    refine (hcm.map (fockAnnihilateCLM y) (fockAnnihilateCLM y).continuous).congr_fun fun z ↦ ?_
    simp
  have h2 : HasSum (fun z : Fin n → ℕ ↦
      meixnerPhi β c hc hc_inj m z • fockCreateCLM z (fockAnnihilateCLM y ψ))
      (meixnerModeCreate β c hc hc_inj m (fockAnnihilateCLM y ψ)) := by
    refine (hasSum_apply_fock (fockAnnihilateCLM y ψ)
      (hasSum_meixnerModeCreate hβ hc hc_inj hc_sum m)).congr_fun fun z ↦ ?_
    simp
  have hsum : HasSum (fun z : Fin n → ℕ ↦
      if y = z then meixnerPhi β c hc hc_inj m z • ψ else 0)
      (fockAnnihilateCLM y (meixnerModeCreate β c hc hc_inj m ψ) +
        meixnerModeCreate β c hc hc_inj m (fockAnnihilateCLM y ψ)) := by
    refine (h1.add h2).congr_fun fun z ↦ ?_
    rw [← smul_add, fockCLM_anticomm_create_annihilate_pi]
    split_ifs <;> simp
  have hite : HasSum (fun z : Fin n → ℕ ↦
      if y = z then meixnerPhi β c hc hc_inj m z • ψ else 0)
      (meixnerPhi β c hc hc_inj m y • ψ) := by
    refine (hasSum_ite_eq y (meixnerPhi β c hc hc_inj m y • ψ)).congr_fun fun z ↦ ?_
    by_cases hyz : y = z
    · subst hyz; simp
    · simp [hyz, Ne.symm hyz]
  exact eq_sub_of_add_eq (hsum.unique hite)

private lemma fockCreateCLM_meixnerModeCreate_anticomm {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (hc_inj : Function.Injective c) (hc_sum : ∑ i, c i < 1)
    [LinearOrder (Fin n → ℕ)] (x m : Fin n → ℕ) (ψ : FockSpace (Fin n → ℕ)) :
    fockCreateCLM x (meixnerModeCreate β c hc hc_inj m ψ) =
      -(meixnerModeCreate β c hc hc_inj m (fockCreateCLM x ψ)) := by
  have h1 : HasSum (fun z : Fin n → ℕ ↦
      meixnerPhi β c hc hc_inj m z • fockCreateCLM x (fockCreateCLM z ψ))
      (fockCreateCLM x (meixnerModeCreate β c hc hc_inj m ψ)) := by
    have hcm : HasSum (fun z : Fin n → ℕ ↦ meixnerPhi β c hc hc_inj m z • fockCreateCLM z ψ)
        (meixnerModeCreate β c hc hc_inj m ψ) := by
      refine (hasSum_apply_fock ψ
        (hasSum_meixnerModeCreate hβ hc hc_inj hc_sum m)).congr_fun fun z ↦ ?_
      simp
    refine (hcm.map (fockCreateCLM x) (fockCreateCLM x).continuous).congr_fun fun z ↦ ?_
    simp
  have h2 : HasSum (fun z : Fin n → ℕ ↦
      meixnerPhi β c hc hc_inj m z • fockCreateCLM z (fockCreateCLM x ψ))
      (meixnerModeCreate β c hc hc_inj m (fockCreateCLM x ψ)) := by
    refine (hasSum_apply_fock (fockCreateCLM x ψ)
      (hasSum_meixnerModeCreate hβ hc hc_inj hc_sum m)).congr_fun fun z ↦ ?_
    simp
  have hzero : HasSum (fun _ : Fin n → ℕ ↦ (0 : FockSpace (Fin n → ℕ)))
      (fockCreateCLM x (meixnerModeCreate β c hc hc_inj m ψ) +
        meixnerModeCreate β c hc hc_inj m (fockCreateCLM x ψ)) := by
    refine (h1.add h2).congr_fun fun z ↦ ?_
    rw [← smul_add, fockCLM_anticomm_create_pi, smul_zero]
  exact eq_neg_of_add_eq_zero_left (hzero.unique hasSum_zero)

/-- Convergence of the position-space Meixner Hamiltonian series on `ĉ_m† ψ` for any
`ψ ∈ fockCore (Fin n → ℕ)`, evaluating explicitly to `ĉ_m† (H_f ψ) + E(m) • ĉ_m† ψ`. -/
theorem hasSum_meixnerFermionHamApply_modeCreate {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (hc_inj : Function.Injective c)
    (hc_sum : ∑ i, c i < 1) [LinearOrder (Fin n → ℕ)] (m : Fin n → ℕ)
    (ψ : fockCore (Fin n → ℕ)) :
    HasSum (fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦
        meixnerHam β c p.1 p.2 •
          fockCreateCLM p.1
            (fockAnnihilateCLM p.2 (meixnerModeCreate β c hc hc_inj m ψ.1)))
      (meixnerModeCreate β c hc hc_inj m (meixnerFermionHam β c ψ).1 +
        meixnerEnergy hc hc_inj m • meixnerModeCreate β c hc hc_inj m ψ.1) := by
  let A : (Fin n → ℕ) × (Fin n → ℕ) → FockSpace (Fin n → ℕ) := fun p ↦
    (meixnerHam β c p.1 p.2 * meixnerPhi β c hc hc_inj m p.2) • fockCreateCLM p.1 ψ.1
  let B : (Fin n → ℕ) × (Fin n → ℕ) → FockSpace (Fin n → ℕ) := fun p ↦
    meixnerHam β c p.1 p.2 •
      fockCreateCLM p.1 (meixnerModeCreate β c hc hc_inj m (fockAnnihilateCLM p.2 ψ.1))
  obtain ⟨C, hC, hH_le⟩ := abs_meixnerHam_le (n := n) hβ hc
  let g : (Fin n → ℕ) → ℝ := fun y ↦
    (C * ‖ψ.1‖) * ((1 + ∑ i, (y i : ℝ)) ^ 1 * |meixnerPhi β c hc hc_inj m y|)
  have hg_sum : Summable g :=
    (summable_abs_one_add_sum_pow_mul_meixnerPhi_row hβ hc hc_inj hc_sum m 1).mul_left
      (C * ‖ψ.1‖)
  have hg_nonneg : ∀ y, 0 ≤ g y := fun y ↦ by
    dsimp [g]
    have hsum_nn : 0 ≤ ∑ i, (y i : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    positivity
  have hA_norm_le : ∀ x y, ‖A (x, y)‖ ≤ g y := fun x y ↦ by
    dsimp [A, g]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, pow_one]
    have hcreate : ‖fockCreateCLM x ψ.1‖ ≤ ‖ψ.1‖ := by
      simpa using (fockCreateCLM x).le_opNorm ψ.1 |>.trans
        (mul_le_of_le_one_left (norm_nonneg ψ.1) (norm_fockCreateCLM_le x))
    have hHxy : |meixnerHam β c x y| ≤ C * (1 + ∑ i, (y i : ℝ)) := by
      rw [meixnerHam_symm]; exact hH_le y x
    calc
      |meixnerHam β c x y| * |meixnerPhi β c hc hc_inj m y| * ‖fockCreateCLM x ψ.1‖
        ≤ (C * (1 + ∑ i, (y i : ℝ))) * |meixnerPhi β c hc hc_inj m y| * ‖ψ.1‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_right hHxy (abs_nonneg _)) hcreate
            (norm_nonneg _) (by positivity)
      _ = (C * ‖ψ.1‖) * ((1 + ∑ i, (y i : ℝ)) * |meixnerPhi β c hc hc_inj m y|) := by ring
  have hA_norm_sum : Summable fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦ ‖A p‖ :=
    (Equiv.summable_iff (Equiv.prodComm (Fin n → ℕ) (Fin n → ℕ))).1
      (summable_norm_meixnerNeighbors_bound (fun p ↦ A (p.2, p.1)) g hg_sum hg_nonneg
        (fun y x hmem ↦ by
          dsimp [A]
          rw [meixnerHam_eq_zero_of_not_mem_meixnerNeighbors β c hmem, zero_mul, zero_smul])
        fun y x ↦ hA_norm_le x y)
  have hA_prod : Summable A := Summable.of_norm hA_norm_sum
  have hA_row : ∀ x : Fin n → ℕ, HasSum (fun y ↦ A (x, y))
      ((meixnerEnergy hc hc_inj m * meixnerPhi β c hc hc_inj m x) • fockCreateCLM x ψ.1) := by
    intro x
    have hfin : HasSum (fun y ↦ A (x, y)) (∑ y ∈ meixnerNeighbors x, A (x, y)) := by
      refine hasSum_sum_of_ne_finset_zero fun y hy ↦ ?_
      dsimp [A]
      rw [meixnerHam_eq_zero_of_snd_not_mem_meixnerNeighbors β c hy, zero_mul, zero_smul]
    have hval : ∑ y ∈ meixnerNeighbors x, A (x, y) =
        (meixnerEnergy hc hc_inj m * meixnerPhi β c hc hc_inj m x) • fockCreateCLM x ψ.1 := by
      dsimp [A]
      rw [← Finset.sum_smul, meixnerHam_phi_eig_finset hβ hc hc_inj x m]
    rwa [hval] at hfin
  have hA_x : HasSum (fun x : Fin n → ℕ ↦
      (meixnerEnergy hc hc_inj m * meixnerPhi β c hc hc_inj m x) • fockCreateCLM x ψ.1)
      (meixnerEnergy hc hc_inj m • meixnerModeCreate β c hc hc_inj m ψ.1) := by
    have hc_x : HasSum (fun x : Fin n → ℕ ↦
        meixnerPhi β c hc hc_inj m x • fockCreateCLM x ψ.1)
        (meixnerModeCreate β c hc hc_inj m ψ.1) := by
      refine (hasSum_apply_fock ψ.1
        (hasSum_meixnerModeCreate hβ hc hc_inj hc_sum m)).congr_fun fun x ↦ ?_
      simp
    exact (hasSum_smul_fock (meixnerEnergy hc hc_inj m) hc_x).congr_fun fun x ↦ by
      rw [smul_smul]
  have hA_hasSum : HasSum A
      (meixnerEnergy hc hc_inj m • meixnerModeCreate β c hc hc_inj m ψ.1) := by
    have hfib := hA_prod.hasSum.prod_fiberwise hA_row
    rw [← hfib.unique hA_x]
    exact hA_prod.hasSum
  have hB_hasSum : HasSum B
      (-(meixnerModeCreate β c hc hc_inj m (meixnerFermionHam β c ψ).1)) := by
    obtain ⟨S, hS⟩ := exists_finset_fockAnnihilate_eq_zero ψ.2
    let P : Finset ((Fin n → ℕ) × (Fin n → ℕ)) := (S.biUnion meixnerNeighbors) ×ˢ S
    have hB_zero : ∀ p ∉ P, B p = 0 := by
      intro p hp
      dsimp [B]
      by_cases hp2 : p.2 ∈ S
      · have hp1 : p.1 ∉ meixnerNeighbors p.2 := fun h ↦
          hp (Finset.mem_product.2 ⟨Finset.mem_biUnion.2 ⟨p.2, hp2, h⟩, hp2⟩)
        rw [meixnerHam_eq_zero_of_not_mem_meixnerNeighbors β c hp1, zero_smul]
      · rw [hS p.2 hp2, map_zero, map_zero, smul_zero]
    have hB_sum : ∑ p ∈ P, B p =
        -(meixnerModeCreate β c hc hc_inj m (meixnerFermionHam β c ψ).1) := by
      have hH_sum := (meixnerFermionHamApply_eq_finset_sum β c ψ.1 S hS).tsum_eq
      rw [meixnerFermionHam_def, meixnerFermionHamApply_def, hH_sum, map_sum,
        ← Finset.sum_neg_distrib]
      dsimp [P, B]
      rw [Finset.sum_product_right]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hsub : (∑ x ∈ S.biUnion meixnerNeighbors,
          meixnerHam β c x y •
            fockCreateCLM x (meixnerModeCreate β c hc hc_inj m (fockAnnihilateCLM y ψ.1))) =
          ∑ x ∈ meixnerNeighbors y,
            meixnerHam β c x y •
              fockCreateCLM x (meixnerModeCreate β c hc hc_inj m (fockAnnihilateCLM y ψ.1)) := by
        symm
        refine Finset.sum_subset (Finset.subset_biUnion_of_mem meixnerNeighbors hy)
          fun x _ hx ↦ ?_
        rw [meixnerHam_eq_zero_of_not_mem_meixnerNeighbors β c hx, zero_smul]
      rw [hsub, map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [fockCreateCLM_meixnerModeCreate_anticomm hβ hc hc_inj hc_sum, map_smul, smul_neg]
    rw [← hB_sum]
    exact hasSum_sum_of_ne_finset_zero hB_zero
  have hsub := hA_hasSum.sub hB_hasSum
  have htarget : meixnerEnergy hc hc_inj m • meixnerModeCreate β c hc hc_inj m ψ.1 -
      -(meixnerModeCreate β c hc hc_inj m (meixnerFermionHam β c ψ).1) =
      meixnerModeCreate β c hc hc_inj m (meixnerFermionHam β c ψ).1 +
        meixnerEnergy hc hc_inj m • meixnerModeCreate β c hc hc_inj m ψ.1 := by
    rw [sub_neg_eq_add, add_comm]
  rw [htarget] at hsub
  refine hsub.congr_fun fun p ↦ ?_
  dsimp [A, B]
  rw [fockAnnihilateCLM_meixnerModeCreate hβ hc hc_inj hc_sum, map_sub, map_smul, smul_sub,
    smul_smul]

/-- Momentum-space creators `ĉ_m†` map `fockCore (Fin n → ℕ)` into the unbounded Hamiltonian
domain `meixnerFermionHamDomain β c`. -/
theorem meixnerModeCreate_mem_meixnerFermionHamDomain {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (hc_inj : Function.Injective c)
    (hc_sum : ∑ i, c i < 1) [LinearOrder (Fin n → ℕ)] (m : Fin n → ℕ)
    {ψ : FockSpace (Fin n → ℕ)} (hψ : ψ ∈ fockCore (Fin n → ℕ)) :
    meixnerModeCreate β c hc hc_inj m ψ ∈ meixnerFermionHamDomain β c :=
  (hasSum_meixnerFermionHamApply_modeCreate hβ hc hc_inj hc_sum m ⟨ψ, hψ⟩).summable

/-- Exact strong creation commutator `[H_f, ĉ_m†] ψ = E(m) ĉ_m† ψ` on `fockCore (Fin n → ℕ)`
via `meixnerFermionHamApply`. -/
theorem meixnerFermionHamApply_comm_create {n : ℕ} {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hc_inj : Function.Injective c) (hc_sum : ∑ i, c i < 1)
    [LinearOrder (Fin n → ℕ)] (m : Fin n → ℕ) (ψ : fockCore (Fin n → ℕ)) :
    meixnerFermionHamApply β c (meixnerModeCreate β c hc hc_inj m ψ.1) -
        meixnerModeCreate β c hc hc_inj m (meixnerFermionHamApply β c ψ.1) =
      meixnerEnergy hc hc_inj m • meixnerModeCreate β c hc hc_inj m ψ.1 := by
  have h := hasSum_meixnerFermionHamApply_modeCreate hβ hc hc_inj hc_sum m ψ
  rw [meixnerFermionHamApply_def, h.tsum_eq, ← meixnerFermionHam_def]
  exact add_sub_cancel_left _ _

/-- Exact strong creation commutator `[H_f, ĉ_m†] ψ = E(m) ĉ_m† ψ` on `fockCore (Fin n → ℕ)`
for the unbounded `LinearPMap` operator `meixnerFermionHamPMap`. -/
theorem meixnerFermionHamPMap_comm_create {n : ℕ} {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hc_inj : Function.Injective c) (hc_sum : ∑ i, c i < 1)
    [LinearOrder (Fin n → ℕ)] (m : Fin n → ℕ) (ψ : fockCore (Fin n → ℕ)) :
    meixnerFermionHamPMap β c
          ⟨meixnerModeCreate β c hc hc_inj m ψ.1,
            meixnerModeCreate_mem_meixnerFermionHamDomain hβ hc hc_inj hc_sum m ψ.2⟩ -
        meixnerModeCreate β c hc hc_inj m
          (meixnerFermionHamPMap β c ⟨ψ.1, fockCore_le_meixnerFermionHamDomain β c ψ.2⟩) =
      meixnerEnergy hc hc_inj m • meixnerModeCreate β c hc hc_inj m ψ.1 :=
  meixnerFermionHamApply_comm_create hβ hc hc_inj hc_sum m ψ

/-! ### 5. Energy Positivity and Non-Vacuity Witness -/

/-- Ground-state energy `E(0) = 0`. -/
theorem meixnerEnergy_zero {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (hc_inj : Function.Injective c) : meixnerEnergy hc hc_inj (0 : Fin n → ℕ) = 0 := by
  simp [meixnerEnergy_def]

/-- Strict positivity `0 < E(m)` for every nonzero excitation `m ≠ 0`. -/
theorem meixnerEnergy_pos_of_ne_zero {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (hc_inj : Function.Injective c) (hc_sum : ∑ i, c i < 1) {m : Fin n → ℕ} (hm : m ≠ 0) :
    0 < meixnerEnergy hc hc_inj m := by
  have hex : ∃ j : Fin n, m j ≠ 0 := by
    by_contra h
    apply hm
    ext j
    have hj : ¬ m j ≠ 0 := fun hne ↦ h ⟨j, hne⟩
    simp only [ne_eq, not_not] at hj
    exact hj
  obtain ⟨j₀, hj₀⟩ := hex
  have hterm : 0 < (m j₀ : ℝ) * meixnerLam hc hc_inj j₀ :=
    mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hj₀)) (meixnerLam_pos hc hc_inj hc_sum j₀)
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ (m j : ℝ) * meixnerLam hc hc_inj j :=
    fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (meixnerLam_pos hc hc_inj hc_sum j).le
  rw [meixnerEnergy_def]
  exact Finset.sum_pos' hnonneg ⟨j₀, Finset.mem_univ j₀, hterm⟩

/-- Non-vacuity witness instantiating `2 ≤ n`, `0 < β`, strictly increasing positive `c` with
`∑ c < 1`, an explicit `LinearOrder (Fin n → ℕ)`, CAR, exact core annihilation commutator,
and mode diagonalization on `fockCore (Fin n → ℕ)`. -/
theorem meixnerFermion_standing_witness :
    ∃ (n : ℕ) (β : ℝ) (c : Fin n → ℝ) (hβ : 0 < β) (hc : ∀ i, 0 < c i)
      (hc_inj : Function.Injective c) (hc_sum : ∑ i, c i < 1),
      2 ≤ n ∧ StrictMono c ∧
      ∃ (inst : LinearOrder (Fin n → ℕ)),
        Nonempty (FockSpace (Fin n → ℕ)) ∧
        IsCarFamily
          (@meixnerModeAnnihilate n β c hc hc_inj inst)
          (@meixnerModeCreate n β c hc hc_inj inst) ∧
        (∀ m (ψ : fockCore (Fin n → ℕ)),
          (@meixnerFermionHam n β c inst
              ⟨@meixnerModeAnnihilate n β c hc hc_inj inst m ψ.1,
                @meixnerModeAnnihilate_mem_fockCore n β hβ c hc hc_inj hc_sum inst m ψ.1 ψ.2⟩).1 -
            @meixnerModeAnnihilate n β c hc hc_inj inst m
              (@meixnerFermionHam n β c inst ψ).1 =
            -(meixnerEnergy hc hc_inj m) •
              @meixnerModeAnnihilate n β c hc hc_inj inst m ψ.1) ∧
        (∀ ψ : fockCore (Fin n → ℕ),
          HasSum (fun m : Fin n → ℕ ↦
              meixnerEnergy hc hc_inj m •
                @meixnerModeCreate n β c hc hc_inj inst m
                  (@meixnerModeAnnihilate n β c hc hc_inj inst m ψ.1))
            (@meixnerFermionHam n β c inst ψ).1) := by
  let c : Fin 2 → ℝ := fun i ↦ ((i.1 : ℝ) + 1) / 5
  have hc_pos : ∀ i, 0 < c i := fun i ↦ by dsimp [c]; positivity
  have hc_mono : StrictMono c := fun i j hij ↦ by
    dsimp [c]
    have hij' : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.2 hij
    linarith
  have hc_sum : ∑ i, c i < 1 := by norm_num [c, Fin.sum_univ_two]
  let instOrd : LinearOrder (Fin 2 → ℕ) :=
    LinearOrder.lift' Encodable.encode Encodable.encode_injective
  refine ⟨2, 1, c, zero_lt_one, hc_pos, hc_mono.injective, hc_sum, by decide, hc_mono,
    instOrd, ⟨0⟩,
    @isCarFamily_meixnerMode 2 1 zero_lt_one c hc_pos hc_mono.injective hc_sum instOrd,
    @meixnerFermionHam_comm_annihilate
      2 1 zero_lt_one c hc_pos hc_mono.injective hc_sum instOrd,
    @hasSum_meixnerFermionHam_diag
      2 1 zero_lt_one c hc_pos hc_mono.injective hc_sum instOrd⟩

end

end

end Papers.arxiv_2502_05455
