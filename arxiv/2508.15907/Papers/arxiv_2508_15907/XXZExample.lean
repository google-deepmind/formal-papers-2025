module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arka Adhikari, Joscha Henheik, Marius Lemm,
   Tom Wessel, "Uniform-in-temperature locality estimates for weakly interacting quantum
   systems", arXiv:2508.15907 (v2), https://arxiv.org/abs/2508.15907v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15907.Defs
public import Papers.arxiv_2508_15907.DecayOfCorrelations
public import Papers.arxiv_2508_15907.LocalIndistinguishability
public import Papers.arxiv_2508_15907.LPPL

/-!
# Disordered XXZ Model and Intended-Domain Non-Vacuity Witness

Formalizes the paradigmatic disordered finite-range XXZ spin-`1/2` Hamiltonian of Example
`ex:XXZ` (`eq:XXZ`) in `arXiv:2508.15907v2`, verifies all spectral-gap, Hermiticity, operator-norm,
and relative form-bound assumptions, matches the local-ball decomposition to the double-sum
formula `eq:XXZ`, and constructs a concrete non-commuting disordered 1D XXZ chain (`D = 1`,
`R = 1`, `q = 2`) jointly instantiating the hypotheses and conclusions of `thm_DoC_explicit`,
`thm_LI_explicit`, and `thm_LPPL_explicit`.

## Main declarations

* Pauli, ladder, and number operators: `pauli1`, `pauli2`, `pauli3`, `sigmaPlus`, `sigmaMinus`,
  `numberOp`, `sigmaPlus_eq`, `sigmaMinus_eq`, `numberOp_eq`, `isHermitian_numberOp`,
  `posSemidef_numberOp`, `sigmaPlus_conjTranspose`, `sigmaMinus_conjTranspose`,
  `norm_numberOp_le`, `norm_sigmaPlus_le`, `norm_sigmaMinus_le`.
* Disordered XXZ Hamiltonian terms: `xxzOnSite`, `isGappedOnSite_xxzOnSite`, `norm_xxzOnSite_le`,
  `xxzHopTerm`, `xxzIsingTerm`, `xxzBallTerm`, `isHermitian_xxzBallTerm`, `norm_xxzBallTerm_le`.
* Quadratic form bounds, relative form-boundedness, and sum identities: `norm_inner_xxzHopTerm_le`,
  `norm_inner_xxzIsingTerm_le`, `isRelFormBounded_xxz`, `V_xxzBallTerm_eq_interior_sum`,
  `V_xxzBallTerm_eq_double_sum`.
* Concrete non-commuting disordered 1D XXZ witness: `site1D`, `xxzChainRegion`,
  `xxzChainSubregion`, `xxzChainOmega`, `xxzChainDelta`, `xxzChainJ12`, `xxzChainJ3`,
  `xxzChainH0`, `xxzChainV`, `xxzChain_H0_mul_V_ne`, `isGappedOnSite_xxzChainH0`,
  `isRelFormBounded_xxzChainV_docA`, `xxz_nonvacuity_witness`, `xxz_satisfies_DoC_LI_LPPL`.

## Source correspondence

Formalizes `arXiv:2508.15907v2`:
* Section 1.2 (`ex:XXZ`, `eq:XXZ`): disordered XXZ model with finite-range couplings;
* Instantiation of Section 2.2 (`thm:DoC`, `thm:LI`) and Section 4 (`thm:LPPL`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_15907

open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

/-! ### 1. Pauli, Ladder, and Number Operators on `ℂ²` -/

section PauliOperators

/-- The first Pauli matrix `σ¹` on `ℂ²`. -/
def pauli1 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

@[simp]
theorem pauli1_apply (i j : Fin 2) : pauli1 i j = if i = j then 0 else 1 :=
  (rfl)

/-- The second Pauli matrix `σ²` on `ℂ²`. -/
def pauli2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then -Complex.I else if i = 1 ∧ j = 0 then Complex.I else 0

@[simp]
theorem pauli2_apply (i j : Fin 2) :
    pauli2 i j =
      if i = 0 ∧ j = 1 then -Complex.I else if i = 1 ∧ j = 0 then Complex.I else 0 :=
  (rfl)

/-- The third Pauli matrix `σ³` on `ℂ²`. -/
def pauli3 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0

@[simp]
theorem pauli3_apply (i j : Fin 2) :
    pauli3 i j = if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0 :=
  (rfl)

/-- `pauli3` is Hermitian. -/
theorem isHermitian_pauli3 : pauli3.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

/-- The spin raising (ladder) operator `σ⁺ = (1/2) (σ¹ + i σ²)`. -/
noncomputable def sigmaPlus : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (pauli1 + Complex.I • pauli2)

/-- Definitional expansion of `sigmaPlus`. -/
theorem sigmaPlus_def : sigmaPlus = (1 / 2 : ℂ) • (pauli1 + Complex.I • pauli2) :=
  (rfl)

/-- Explicit matrix representation of `sigmaPlus`. -/
theorem sigmaPlus_eq : sigmaPlus = Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaPlus_def]
  ring

@[simp]
theorem sigmaPlus_apply (i j : Fin 2) : sigmaPlus i j = if i = 0 ∧ j = 1 then 1 else 0 := by
  rw [sigmaPlus_eq]; rfl

/-- The spin lowering (ladder) operator `σ⁻ = (1/2) (σ¹ - i σ²)`. -/
noncomputable def sigmaMinus : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (pauli1 - Complex.I • pauli2)

/-- Definitional expansion of `sigmaMinus`. -/
theorem sigmaMinus_def : sigmaMinus = (1 / 2 : ℂ) • (pauli1 - Complex.I • pauli2) :=
  (rfl)

/-- Explicit matrix representation of `sigmaMinus`. -/
theorem sigmaMinus_eq : sigmaMinus = Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaMinus_def]
  ring

@[simp]
theorem sigmaMinus_apply (i j : Fin 2) : sigmaMinus i j = if i = 1 ∧ j = 0 then 1 else 0 := by
  rw [sigmaMinus_eq]; rfl

/-- The single-site number operator `𝒩 = (1/2) (1 - σ³)`. -/
noncomputable def numberOp : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 - pauli3)

/-- Definitional expansion of `numberOp`. -/
theorem numberOp_def : numberOp = (1 / 2 : ℂ) • (1 - pauli3) :=
  (rfl)

/-- Explicit matrix representation of `numberOp`. -/
theorem numberOp_eq : numberOp = Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [numberOp_def]
  ring

@[simp]
theorem numberOp_apply (i j : Fin 2) : numberOp i j = if i = 1 ∧ j = 1 then 1 else 0 := by
  rw [numberOp_eq]; rfl

/-- `numberOp` is Hermitian. -/
theorem isHermitian_numberOp : numberOp.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

/-- `numberOp` is positive semidefinite. -/
theorem posSemidef_numberOp : numberOp.PosSemidef := by
  rw [posSemidef_iff_inner_toEuclideanLin_nonneg]
  refine ⟨isHermitian_numberOp, fun ψ ↦ ?_⟩
  rw [inner_toEuclideanLin_eq_dotProduct]
  have hval : star ψ.ofLp ⬝ᵥ numberOp *ᵥ ψ.ofLp = starRingEnd ℂ (ψ 1) * ψ 1 := by
    simp [dotProduct, mulVec, Fin.sum_univ_two]
  rw [hval, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

@[simp]
theorem sigmaPlus_conjTranspose : sigmaPlusᴴ = sigmaMinus := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

@[simp]
theorem sigmaMinus_conjTranspose : sigmaMinusᴴ = sigmaPlus := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

@[simp]
theorem sigmaMinus_mul_sigmaPlus : sigmaMinus * sigmaPlus = numberOp := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

@[simp]
theorem numberOp_mul_numberOp : numberOp * numberOp = numberOp := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma norm_single_entry_le_one (i₀ j₀ : Fin 2) {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ∀ i j, A i j = if i = i₀ ∧ j = j₀ then 1 else 0) :
    ‖A‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  have hrow : ∀ i : Fin 2, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) A ψ) i‖ ^ 2 =
      if i = i₀ then ‖ψ j₀‖ ^ 2 else 0 := fun i ↦ by
    have hmul : (Matrix.toEuclideanCLM (𝕜 := ℂ) A ψ) i = if i = i₀ then ψ j₀ else 0 := by
      change (A *ᵥ ψ.ofLp) i = _
      simp only [mulVec, dotProduct, hA]
      by_cases hi : i = i₀
      · subst hi; simp [Finset.sum_ite_eq']
      · simp [hi]
    rw [hmul]; split_ifs <;> simp
  simp only [hrow, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact Finset.single_le_sum (f := fun j : Fin 2 ↦ ‖ψ j‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀)

/-- Operator-norm bound `‖𝒩‖ ≤ 1`. -/
theorem norm_numberOp_le : ‖numberOp‖ ≤ 1 :=
  norm_single_entry_le_one 1 1 numberOp_apply

/-- Operator-norm bound `‖σ⁺‖ ≤ 1`. -/
theorem norm_sigmaPlus_le : ‖sigmaPlus‖ ≤ 1 :=
  norm_single_entry_le_one 0 1 sigmaPlus_apply

/-- Operator-norm bound `‖σ⁻‖ ≤ 1`. -/
theorem norm_sigmaMinus_le : ‖sigmaMinus‖ ≤ 1 :=
  norm_single_entry_le_one 1 0 sigmaMinus_apply

end PauliOperators

/-! ### 2. Disordered XXZ On-Site and Local Ball Interaction Terms -/

section XXZHamiltonian

variable {D : ℕ}

private lemma onSiteTerm_const_mul {Λ : Finset (Lattice D)} {x : Lattice D} (hx : x ∈ Λ)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    onSiteTerm (fun _ ↦ A) Λ x hx * onSiteTerm (fun _ ↦ B) Λ x hx =
      onSiteTerm (fun _ ↦ A * B) Λ x hx := by
  rw [onSiteTerm_def, onSiteTerm_def, onSiteTerm_def, ← map_mul, ← siteOp_mul]

private lemma onSiteTerm_const_conjTranspose {Λ : Finset (Lattice D)} {x : Lattice D}
    (hx : x ∈ Λ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (onSiteTerm (fun _ ↦ A) Λ x hx)ᴴ = onSiteTerm (fun _ ↦ Aᴴ) Λ x hx := by
  rw [onSiteTerm_def, onSiteTerm_def, ← Matrix.star_eq_conjTranspose, ← map_star,
    Matrix.star_eq_conjTranspose, ← siteOp_conjTranspose]

private lemma commute_onSiteTerm_of_ne {Λ : Finset (Lattice D)} {x y : Lattice D}
    (hx : x ∈ Λ) (hy : y ∈ Λ) (hxy : x ≠ y) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (onSiteTerm (fun _ ↦ A) Λ x hx) (onSiteTerm (fun _ ↦ B) Λ y hy) := by
  rw [onSiteTerm_def, onSiteTerm_def]
  exact TauCeti.QuantumSpin.commute_inclusion_inclusion _ _ (Finset.disjoint_singleton.mpr hxy) _ _

private lemma norm_onSiteTerm_const {Λ : Finset (Lattice D)} {x : Lattice D} (hx : x ∈ Λ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖onSiteTerm (fun _ ↦ A) Λ x hx‖ = ‖A‖ := by
  rw [onSiteTerm_def, norm_inclusion, norm_siteOp]

private lemma norm_smul_onSite_mul_le {Λ : Finset (Lattice D)} {x y : Lattice D}
    (hx : x ∈ Λ) (hy : y ∈ Λ) (c : ℂ) {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ‖c • (onSiteTerm (fun _ ↦ A) Λ x hx * onSiteTerm (fun _ ↦ B) Λ y hy)‖ ≤ ‖c‖ := by
  rw [norm_smul]
  calc ‖c‖ * ‖onSiteTerm (fun _ ↦ A) Λ x hx * onSiteTerm (fun _ ↦ B) Λ y hy‖
      ≤ ‖c‖ * (‖onSiteTerm (fun _ ↦ A) Λ x hx‖ * ‖onSiteTerm (fun _ ↦ B) Λ y hy‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg c)
    _ = ‖c‖ * (‖A‖ * ‖B‖) := by rw [norm_onSiteTerm_const, norm_onSiteTerm_const]
    _ ≤ ‖c‖ * (1 * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hA hB (norm_nonneg _) zero_le_one) (norm_nonneg c)
    _ = ‖c‖ := by ring

/-- The disordered XXZ on-site term `(1 + λ ω_x) 𝒩` of `eq:XXZ`. -/
noncomputable def xxzOnSite (lam : ℝ) (ω : Lattice D → ℝ) (x : Lattice D) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 + lam * ω x : ℝ) : ℂ) • numberOp

/-- Definitional expansion of `xxzOnSite`. -/
theorem xxzOnSite_def (lam : ℝ) (ω : Lattice D → ℝ) (x : Lattice D) :
    xxzOnSite lam ω x = ((1 + lam * ω x : ℝ) : ℂ) • numberOp :=
  (rfl)

/-- The single-site number operator `𝒩` has unique ground state `|0⟩ = (1, 0)ᵀ` and spectral gap
`1`. -/
theorem isGappedOnSite_numberOp : IsGappedOnSite numberOp := by
  rw [isGappedOnSite_def]
  refine ⟨posSemidef_numberOp, WithLp.toLp 2 ![1, 0], ?_, ?_, ?_⟩
  · have hsq : ‖(WithLp.toLp 2 (![(1 : ℂ), 0]) : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 1 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    nlinarith [norm_nonneg (WithLp.toLp 2 (![(1 : ℂ), 0]) : EuclideanSpace ℂ (Fin 2))]
  · ext i; fin_cases i <;> simp [Matrix.toLpLin_apply, mulVec, dotProduct]
  · intro ψ hψ
    have h0 : ψ 0 = 0 := by
      simpa [PiLp.inner_apply, RCLike.inner_apply', Fin.sum_univ_two] using hψ
    have hnorm : ‖ψ‖ ^ 2 = ‖ψ 1‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, h0]
    have hval : star ψ.ofLp ⬝ᵥ numberOp *ᵥ ψ.ofLp = starRingEnd ℂ (ψ 1) * ψ 1 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two]
    rw [inner_toEuclideanLin_eq_dotProduct, hval, RCLike.conj_mul, hnorm]
    norm_cast

/-- Each disordered XXZ on-site term `(1 + λ ω_x) 𝒩` satisfies `IsGappedOnSite` whenever
`λ ≥ 0` and `ω_x ∈ [0, 1]`. -/
theorem isGappedOnSite_xxzOnSite {lam : ℝ} {ω : Lattice D → ℝ} {x : Lattice D}
    (hlam : 0 ≤ lam) (hω : ω x ∈ Set.Icc (0 : ℝ) 1) :
    IsGappedOnSite (xxzOnSite lam ω x) := by
  rw [xxzOnSite_def]
  exact isGappedOnSite_numberOp.scale (by nlinarith [hω.1])

/-- Uniform operator-norm bound `‖xxzOnSite lam ω x‖ ≤ 1 + lam` for `λ ≥ 0` and `ω_x ∈ [0, 1]`. -/
theorem norm_xxzOnSite_le {lam : ℝ} {ω : Lattice D → ℝ} {x : Lattice D}
    (hlam : 0 ≤ lam) (hω : ω x ∈ Set.Icc (0 : ℝ) 1) :
    ‖xxzOnSite lam ω x‖ ≤ 1 + lam := by
  rw [xxzOnSite_def, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by nlinarith [hω.1])]
  calc (1 + lam * ω x) * ‖numberOp‖
      ≤ (1 + lam * ω x) * 1 := mul_le_mul_of_nonneg_left norm_numberOp_le (by nlinarith [hω.1])
    _ ≤ 1 + lam := by nlinarith [hω.2]

/-- Symmetrized hopping pair operator `c (σ⁺_x σ⁻_y) + c̄ (σ⁺_y σ⁻_x)` on `B_R(x)`. For `y ≠ x`,
this equals `c (σ⁺_x σ⁻_y) + c̄ (σ⁻_x σ⁺_y)`, and it is Hermitian for all `x, y, c`. -/
noncomputable def xxzHopTerm (R : ℕ) (x y : Lattice D) (hy : y ∈ latticeBall R x) (c : ℂ) :
    LocalAlg (latticeBall R x) 2 :=
  c • (onSiteTerm (fun _ ↦ sigmaPlus) (latticeBall R x) x (self_mem_latticeBall R x) *
        onSiteTerm (fun _ ↦ sigmaMinus) (latticeBall R x) y hy) +
    star c • (onSiteTerm (fun _ ↦ sigmaPlus) (latticeBall R x) y hy *
        onSiteTerm (fun _ ↦ sigmaMinus) (latticeBall R x) x (self_mem_latticeBall R x))

/-- Definitional expansion of `xxzHopTerm`. -/
theorem xxzHopTerm_def (R : ℕ) (x y : Lattice D) (hy : y ∈ latticeBall R x) (c : ℂ) :
    xxzHopTerm R x y hy c =
      c • (onSiteTerm (fun _ ↦ sigmaPlus) (latticeBall R x) x (self_mem_latticeBall R x) *
            onSiteTerm (fun _ ↦ sigmaMinus) (latticeBall R x) y hy) +
        star c • (onSiteTerm (fun _ ↦ sigmaPlus) (latticeBall R x) y hy *
            onSiteTerm (fun _ ↦ sigmaMinus) (latticeBall R x) x (self_mem_latticeBall R x)) :=
  (rfl)

@[simp]
theorem xxzHopTerm_zero (R : ℕ) (x y : Lattice D) (hy : y ∈ latticeBall R x) :
    xxzHopTerm R x y hy 0 = 0 := by
  simp [xxzHopTerm_def]

/-- For distinct sites `y ≠ x`, `xxzHopTerm` matches `c σ⁺_x σ⁻_y + c̄ σ⁻_x σ⁺_y`. -/
theorem xxzHopTerm_eq_of_ne (R : ℕ) {x y : Lattice D} (hy : y ∈ latticeBall R x)
    (hxy : y ≠ x) (c : ℂ) :
    xxzHopTerm R x y hy c =
      c • (onSiteTerm (fun _ ↦ sigmaPlus) (latticeBall R x) x (self_mem_latticeBall R x) *
            onSiteTerm (fun _ ↦ sigmaMinus) (latticeBall R x) y hy) +
        star c • (onSiteTerm (fun _ ↦ sigmaMinus) (latticeBall R x) x (self_mem_latticeBall R x) *
            onSiteTerm (fun _ ↦ sigmaPlus) (latticeBall R x) y hy) := by
  rw [xxzHopTerm_def,
    (commute_onSiteTerm_of_ne hy (self_mem_latticeBall R x) hxy sigmaPlus sigmaMinus).eq]

/-- `xxzHopTerm` is always Hermitian. -/
theorem isHermitian_xxzHopTerm (R : ℕ) (x y : Lattice D) (hy : y ∈ latticeBall R x) (c : ℂ) :
    (xxzHopTerm R x y hy c).IsHermitian := by
  rw [Matrix.IsHermitian, xxzHopTerm_def, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    onSiteTerm_const_conjTranspose, onSiteTerm_const_conjTranspose,
    onSiteTerm_const_conjTranspose, onSiteTerm_const_conjTranspose,
    sigmaPlus_conjTranspose, sigmaMinus_conjTranspose, star_star, add_comm]

/-- Operator-norm bound `‖xxzHopTerm R x y hy c‖ ≤ 2 ‖c‖`. -/
theorem norm_xxzHopTerm_le (R : ℕ) (x y : Lattice D) (hy : y ∈ latticeBall R x) (c : ℂ) :
    ‖xxzHopTerm R x y hy c‖ ≤ 2 * ‖c‖ := by
  rw [xxzHopTerm_def]
  have h1 := norm_smul_onSite_mul_le (self_mem_latticeBall R x) hy c
    norm_sigmaPlus_le norm_sigmaMinus_le
  have h2 := norm_smul_onSite_mul_le hy (self_mem_latticeBall R x) (star c)
    norm_sigmaPlus_le norm_sigmaMinus_le
  rw [norm_star] at h2
  linarith [norm_add_le
    (c • (onSiteTerm (fun _ ↦ sigmaPlus) (latticeBall R x) x (self_mem_latticeBall R x) *
      onSiteTerm (fun _ ↦ sigmaMinus) (latticeBall R x) y hy))
    (star c • (onSiteTerm (fun _ ↦ sigmaPlus) (latticeBall R x) y hy *
      onSiteTerm (fun _ ↦ sigmaMinus) (latticeBall R x) x (self_mem_latticeBall R x)))]

/-- Ising pair interaction term `r 𝒩_x 𝒩_y` on `B_R(x)`. -/
noncomputable def xxzIsingTerm (R : ℕ) (x y : Lattice D) (hy : y ∈ latticeBall R x) (r : ℝ) :
    LocalAlg (latticeBall R x) 2 :=
  (r : ℂ) • (onSiteTerm (fun _ ↦ numberOp) (latticeBall R x) x (self_mem_latticeBall R x) *
    onSiteTerm (fun _ ↦ numberOp) (latticeBall R x) y hy)

/-- Definitional expansion of `xxzIsingTerm`. -/
theorem xxzIsingTerm_def (R : ℕ) (x y : Lattice D) (hy : y ∈ latticeBall R x) (r : ℝ) :
    xxzIsingTerm R x y hy r =
      (r : ℂ) • (onSiteTerm (fun _ ↦ numberOp) (latticeBall R x) x (self_mem_latticeBall R x) *
        onSiteTerm (fun _ ↦ numberOp) (latticeBall R x) y hy) :=
  (rfl)

/-- `xxzIsingTerm` is always Hermitian. -/
theorem isHermitian_xxzIsingTerm (R : ℕ) (x y : Lattice D) (hy : y ∈ latticeBall R x) (r : ℝ) :
    (xxzIsingTerm R x y hy r).IsHermitian := by
  rw [Matrix.IsHermitian, xxzIsingTerm_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    onSiteTerm_const_conjTranspose, onSiteTerm_const_conjTranspose, isHermitian_numberOp.eq,
    Complex.star_def, Complex.conj_ofReal]
  by_cases hxy : y = x
  · subst hxy; rfl
  · rw [(commute_onSiteTerm_of_ne hy (self_mem_latticeBall R x) hxy numberOp numberOp).eq]

/-- Operator-norm bound `‖xxzIsingTerm R x y hy r‖ ≤ |r|`. -/
theorem norm_xxzIsingTerm_le (R : ℕ) (x y : Lattice D) (hy : y ∈ latticeBall R x) (r : ℝ) :
    ‖xxzIsingTerm R x y hy r‖ ≤ |r| := by
  rw [xxzIsingTerm_def]
  have h := norm_smul_onSite_mul_le (self_mem_latticeBall R x) hy (r : ℂ)
    norm_numberOp_le norm_numberOp_le
  simpa [Complex.norm_real] using h

/-- Local ball interaction term `v_x ∈ LocalAlg (B_R(x)) 2` for the finite-range XXZ model. -/
noncomputable def xxzBallTerm (R : ℕ) (J12 J3 : Lattice D → Lattice D → ℂ) (x : Lattice D) :
    LocalAlg (latticeBall R x) 2 :=
  ∑ y ∈ (latticeBall R x).attach,
    (xxzHopTerm R x y.1 y.2 ((J12 x y.1).re : ℂ) +
      xxzIsingTerm R x y.1 y.2 (J3 x y.1).re)

/-- Definitional expansion of `xxzBallTerm`. -/
theorem xxzBallTerm_def (R : ℕ) (J12 J3 : Lattice D → Lattice D → ℂ) (x : Lattice D) :
    xxzBallTerm R J12 J3 x =
      ∑ y ∈ (latticeBall R x).attach,
        (xxzHopTerm R x y.1 y.2 ((J12 x y.1).re : ℂ) +
          xxzIsingTerm R x y.1 y.2 (J3 x y.1).re) :=
  (rfl)

/-- Every local XXZ ball interaction term `xxzBallTerm R J12 J3 x` is Hermitian. -/
theorem isHermitian_xxzBallTerm (R : ℕ) (J12 J3 : Lattice D → Lattice D → ℂ) (x : Lattice D) :
    (xxzBallTerm R J12 J3 x).IsHermitian := by
  rw [xxzBallTerm_def, Matrix.isHermitian_iff_isSelfAdjoint]
  refine isSelfAdjoint_sum _ fun y _ ↦ IsSelfAdjoint.add ?_ ?_
  · exact (isHermitian_xxzHopTerm R x y.1 y.2 ((J12 x y.1).re : ℂ)).isSelfAdjoint
  · exact (isHermitian_xxzIsingTerm R x y.1 y.2 (J3 x y.1).re).isSelfAdjoint

/-- Uniform operator-norm bound for `xxzBallTerm R J12 J3 x`. -/
theorem norm_xxzBallTerm_le (R : ℕ) {J12 J3 : Lattice D → Lattice D → ℂ} {M12 M3 : ℝ}
    (hM12 : ∀ u v, ‖J12 u v‖ ≤ M12) (hM3 : ∀ u v, ‖J3 u v‖ ≤ M3) (x : Lattice D) :
    ‖xxzBallTerm R J12 J3 x‖ ≤ (#(latticeBall R (0 : Lattice D)) : ℝ) * (2 * M12 + M3) := by
  rw [xxzBallTerm_def]
  calc ‖∑ y ∈ (latticeBall R x).attach, _‖
      ≤ ∑ y ∈ (latticeBall R x).attach,
          ‖xxzHopTerm R x y.1 y.2 ((J12 x y.1).re : ℂ) +
            xxzIsingTerm R x y.1 y.2 (J3 x y.1).re‖ := norm_sum_le _ _
    _ ≤ ∑ _y ∈ (latticeBall R x).attach, (2 * M12 + M3) := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        have hhop : ‖xxzHopTerm R x y.1 y.2 ((J12 x y.1).re : ℂ)‖ ≤ 2 * M12 := by
          have hb := norm_xxzHopTerm_le R x y.1 y.2 ((J12 x y.1).re : ℂ)
          have habs : ‖((J12 x y.1).re : ℂ)‖ ≤ M12 := by
            rw [Complex.norm_real]
            exact (Complex.abs_re_le_norm (J12 x y.1)).trans (hM12 x y.1)
          linarith
        have hising : ‖xxzIsingTerm R x y.1 y.2 (J3 x y.1).re‖ ≤ M3 := by
          have habs := (Complex.abs_re_le_norm (J3 x y.1)).trans (hM3 x y.1)
          linarith [norm_xxzIsingTerm_le R x y.1 y.2 (J3 x y.1).re]
        exact (norm_add_le _ _).trans (add_le_add hhop hising)
    _ = (#(latticeBall R (0 : Lattice D)) : ℝ) * (2 * M12 + M3) := by
        rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, card_latticeBall_eq R x]

end XXZHamiltonian

/-! ### 3. Quadratic Form Bounds and Relative Form-Boundedness (`eq:formbound`) -/

section XXZFormBound

variable {D : ℕ}

private lemma toEuclideanLin_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    (A * B).toEuclideanLin ψ = A.toEuclideanLin (B.toEuclideanLin ψ) := by
  change Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (A * B) ψ =
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B ψ)
  rw [map_mul]; rfl

private lemma norm_sq_onSite_eq_numberOp (R : ℕ) (x z : Lattice D) (hz : z ∈ latticeBall R x)
    {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : Aᴴ * A = numberOp)
    (ψ : EuclideanSpace ℂ (latticeBall R x → Fin 2)) :
    ‖(onSiteTerm (fun _ ↦ A) (latticeBall R x) z hz).toEuclideanLin ψ‖ ^ 2 =
      (⟪ψ, (onSiteTerm (fun _ ↦ numberOp) (latticeBall R x) z hz).toEuclideanLin ψ⟫_ℂ).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  change (⟪(onSiteTerm (fun _ ↦ A) (latticeBall R x) z hz).toEuclideanLin ψ,
    (onSiteTerm (fun _ ↦ A) (latticeBall R x) z hz).toEuclideanLin ψ⟫_ℂ).re = _
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    ← toEuclideanLin_mul_apply, onSiteTerm_const_conjTranspose, onSiteTerm_const_mul, hA]

/-- Exact quadratic form bound for a hopping pair `xxzHopTerm` at distinct sites `y ≠ x`. -/
theorem norm_inner_xxzHopTerm_le (R : ℕ) {x y : Lattice D} (hy : y ∈ latticeBall R x)
    (hxy : y ≠ x) (c : ℂ) (ψ : EuclideanSpace ℂ (latticeBall R x → Fin 2)) :
    ‖⟪ψ, (xxzHopTerm R x y hy c).toEuclideanLin ψ⟫_ℂ‖ ≤
      ‖c‖ * ((⟪ψ, (onSiteTerm (fun _ ↦ numberOp) (latticeBall R x) x
          (self_mem_latticeBall R x)).toEuclideanLin ψ⟫_ℂ).re +
        (⟪ψ, (onSiteTerm (fun _ ↦ numberOp) (latticeBall R x) y hy).toEuclideanLin ψ⟫_ℂ).re) := by
  let M : LocalAlg (latticeBall R x) 2 :=
    c • (onSiteTerm (fun _ ↦ sigmaPlus) (latticeBall R x) x (self_mem_latticeBall R x) *
      onSiteTerm (fun _ ↦ sigmaMinus) (latticeBall R x) y hy)
  have hhop_eq : xxzHopTerm R x y hy c = M + Mᴴ := by
    rw [xxzHopTerm_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      onSiteTerm_const_conjTranspose, onSiteTerm_const_conjTranspose,
      sigmaPlus_conjTranspose, sigmaMinus_conjTranspose]
  have hM_adj : ⟪ψ, Mᴴ.toEuclideanLin ψ⟫_ℂ = starRingEnd ℂ ⟪ψ, M.toEuclideanLin ψ⟫_ℂ := by
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      inner_conj_symm]
  have hnorm_sum : ‖⟪ψ, (xxzHopTerm R x y hy c).toEuclideanLin ψ⟫_ℂ‖ ≤
      2 * ‖⟪ψ, M.toEuclideanLin ψ⟫_ℂ‖ := by
    rw [hhop_eq, map_add, LinearMap.add_apply, inner_add_right, hM_adj]
    calc ‖⟪ψ, M.toEuclideanLin ψ⟫_ℂ + starRingEnd ℂ ⟪ψ, M.toEuclideanLin ψ⟫_ℂ‖
        ≤ ‖⟪ψ, M.toEuclideanLin ψ⟫_ℂ‖ + ‖starRingEnd ℂ ⟪ψ, M.toEuclideanLin ψ⟫_ℂ‖ :=
          norm_add_le _ _
      _ = 2 * ‖⟪ψ, M.toEuclideanLin ψ⟫_ℂ‖ := by rw [RCLike.norm_conj]; ring
  let u := (onSiteTerm (fun _ ↦ sigmaPlus) (latticeBall R x) y hy).toEuclideanLin ψ
  let v := (onSiteTerm (fun _ ↦ sigmaPlus) (latticeBall R x) x
    (self_mem_latticeBall R x)).toEuclideanLin ψ
  have hM_inner : ⟪ψ, M.toEuclideanLin ψ⟫_ℂ = c * ⟪u, v⟫_ℂ := by
    have hcomm := (commute_onSiteTerm_of_ne (self_mem_latticeBall R x) hy hxy.symm
      sigmaPlus sigmaMinus).eq
    dsimp only [M, u, v]
    rw [hcomm, map_smul, LinearMap.smul_apply, inner_smul_right, toEuclideanLin_mul_apply]
    congr 1
    rw [← sigmaPlus_conjTranspose, ← onSiteTerm_const_conjTranspose,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  have hcs : ‖⟪ψ, M.toEuclideanLin ψ⟫_ℂ‖ ≤ ‖c‖ * (‖u‖ * ‖v‖) := by
    rw [hM_inner, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_inner_le_norm u v) (norm_nonneg c)
  have hamgm : 2 * (‖u‖ * ‖v‖) ≤ ‖v‖ ^ 2 + ‖u‖ ^ 2 := by nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  have hP : sigmaPlusᴴ * sigmaPlus = numberOp := by
    rw [sigmaPlus_conjTranspose, sigmaMinus_mul_sigmaPlus]
  calc ‖⟪ψ, (xxzHopTerm R x y hy c).toEuclideanLin ψ⟫_ℂ‖
      ≤ 2 * (‖c‖ * (‖u‖ * ‖v‖)) := hnorm_sum.trans (mul_le_mul_of_nonneg_left hcs zero_le_two)
    _ = ‖c‖ * (2 * (‖u‖ * ‖v‖)) := by ring
    _ ≤ ‖c‖ * (‖v‖ ^ 2 + ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left hamgm (norm_nonneg c)
    _ = _ := by
        rw [norm_sq_onSite_eq_numberOp R x x (self_mem_latticeBall R x) hP ψ,
          norm_sq_onSite_eq_numberOp R x y hy hP ψ]

/-- Exact quadratic form bound for an Ising pair `xxzIsingTerm`. -/
theorem norm_inner_xxzIsingTerm_le (R : ℕ) {x y : Lattice D} (hy : y ∈ latticeBall R x)
    (r : ℝ) (ψ : EuclideanSpace ℂ (latticeBall R x → Fin 2)) :
    ‖⟪ψ, (xxzIsingTerm R x y hy r).toEuclideanLin ψ⟫_ℂ‖ ≤
      |r| * (⟪ψ, (onSiteTerm (fun _ ↦ numberOp) (latticeBall R x) x
        (self_mem_latticeBall R x)).toEuclideanLin ψ⟫_ℂ).re := by
  let Nx := onSiteTerm (fun _ ↦ numberOp) (latticeBall R x) x (self_mem_latticeBall R x)
  let Ny := onSiteTerm (fun _ ↦ numberOp) (latticeBall R x) y hy
  have hcomm : Nx * Ny = Ny * Nx := by
    by_cases hxy : x = y
    · subst hxy; rfl
    · exact (commute_onSiteTerm_of_ne (self_mem_latticeBall R x) hy hxy numberOp numberOp).eq
  have hprod : Nx * Ny = Nxᴴ * (Ny * Nx) := by
    calc Nx * Ny = Ny * Nx := hcomm
      _ = Ny * (Nx * Nx) := by rw [onSiteTerm_const_mul, numberOp_mul_numberOp]
      _ = (Ny * Nx) * Nx := by rw [mul_assoc]
      _ = (Nx * Ny) * Nx := by rw [hcomm]
      _ = Nxᴴ * (Ny * Nx) := by
          rw [mul_assoc, onSiteTerm_const_conjTranspose, isHermitian_numberOp.eq]
  let w := Nx.toEuclideanLin ψ
  have hinner : ⟪ψ, (Nx * Ny).toEuclideanLin ψ⟫_ℂ = ⟪w, Ny.toEuclideanLin w⟫_ℂ := by
    rw [hprod, toEuclideanLin_mul_apply, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_right, toEuclideanLin_mul_apply]
  have hNy_norm : ‖Ny‖ ≤ 1 := by
    dsimp only [Ny]; rw [norm_onSiteTerm_const]; exact norm_numberOp_le
  have hcs : ‖⟪w, Ny.toEuclideanLin w⟫_ℂ‖ ≤ ‖w‖ ^ 2 := by
    calc ‖⟪w, Ny.toEuclideanLin w⟫_ℂ‖
        ≤ ‖w‖ * ‖Ny.toEuclideanLin w‖ := norm_inner_le_norm w _
      _ ≤ ‖w‖ * (‖Ny‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := ℂ) Ny).le_opNorm w)
            (norm_nonneg w)
      _ ≤ ‖w‖ * (1 * ‖w‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNy_norm (norm_nonneg w))
            (norm_nonneg w)
      _ = ‖w‖ ^ 2 := by ring
  have hN : numberOpᴴ * numberOp = numberOp := by
    rw [isHermitian_numberOp.eq, numberOp_mul_numberOp]
  rw [xxzIsingTerm_def, map_smul, LinearMap.smul_apply, inner_smul_right, norm_mul,
    Complex.norm_real, Real.norm_eq_abs]
  calc |r| * ‖⟪ψ, (Nx * Ny).toEuclideanLin ψ⟫_ℂ‖
      ≤ |r| * ‖w‖ ^ 2 := by rw [hinner]; exact mul_le_mul_of_nonneg_left hcs (abs_nonneg r)
    _ = _ := by rw [norm_sq_onSite_eq_numberOp R x x (self_mem_latticeBall R x) hN ψ]

/-- Relative form-boundedness of the disordered finite-range XXZ interaction `xxzBallTerm` with
respect to `xxzOnSite` (`ex:XXZ`, `eq:formbound`). -/
theorem isRelFormBounded_xxz (R : ℕ) {lam δ a : ℝ} {ω : Lattice D → ℝ}
    {J12 J3 : Lattice D → Lattice D → ℂ}
    (hlam : 0 ≤ lam) (hω : ∀ z, ω z ∈ Set.Icc (0 : ℝ) 1)
    (hJ12 : ∀ x y, ‖J12 x y‖ ≤ δ) (hJ3 : ∀ x y, ‖J3 x y‖ ≤ δ)
    (hJ12_diag : ∀ x, J12 x x = 0)
    (hδ : 4 * (#(latticeBall R (0 : Lattice D)) : ℝ) ^ 2 * δ ≤ a) :
    IsRelFormBounded R (xxzOnSite lam ω) (xxzBallTerm R J12 J3) a := by
  rw [isRelFormBounded_def]
  refine ⟨isHermitian_xxzBallTerm R J12 J3, fun x ψ ↦ ?_⟩
  have hδ0 : 0 ≤ δ := (norm_nonneg (J12 x x)).trans (hJ12 x x)
  set n : ℝ := (#(latticeBall R (0 : Lattice D)) : ℝ)
  have hn1 : 1 ≤ n := by
    dsimp only [n]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (card_latticeBall_pos R (0 : Lattice D)).ne'
  have hn_pos : 0 < n := by linarith
  let E : {z : Lattice D // z ∈ latticeBall R x} → ℝ := fun z ↦
    (⟪ψ, (onSiteTerm (fun _ ↦ numberOp) (latticeBall R x) z.1 z.2).toEuclideanLin ψ⟫_ℂ).re
  have hE_nonneg : ∀ z, 0 ≤ E z := fun z ↦
    (posSemidef_iff_inner_toEuclideanLin_nonneg.mp
      (posSemidef_onSiteTerm z.2 posSemidef_numberOp)).2 ψ
  set Q0 : ℝ := (⟪ψ, (H0 (xxzOnSite lam ω) (latticeBall R x)).toEuclideanLin ψ⟫_ℂ).re
  have hsum_E_le : ∑ z ∈ (latticeBall R x).attach, E z ≤ Q0 := by
    dsimp only [Q0]
    rw [H0_def, map_sum, LinearMap.sum_apply, inner_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    have hsmul : onSiteTerm (xxzOnSite lam ω) (latticeBall R x) z.1 z.2 =
        ((1 + lam * ω z.1 : ℝ) : ℂ) •
          onSiteTerm (fun _ ↦ numberOp) (latticeBall R x) z.1 z.2 := by
      rw [onSiteTerm_def, onSiteTerm_def, xxzOnSite_def, siteOp_smul, map_smul]
    rw [hsmul, map_smul, LinearMap.smul_apply, inner_smul_right, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hge1 : 1 ≤ 1 + lam * ω z.1 := by nlinarith [(hω z.1).1]
    nlinarith [hE_nonneg z]
  have hEx_le : E ⟨x, self_mem_latticeBall R x⟩ ≤ Q0 :=
    (Finset.single_le_sum (fun z _ ↦ hE_nonneg z)
      (Finset.mem_attach _ ⟨x, self_mem_latticeBall R x⟩)).trans hsum_E_le
  have hQ0_nonneg : 0 ≤ Q0 := (hE_nonneg ⟨x, self_mem_latticeBall R x⟩).trans hEx_le
  have hterm_le : ∀ y ∈ (latticeBall R x).attach,
      ‖⟪ψ, (xxzHopTerm R x y.1 y.2 ((J12 x y.1).re : ℂ) +
        xxzIsingTerm R x y.1 y.2 (J3 x y.1).re).toEuclideanLin ψ⟫_ℂ‖ ≤
        2 * δ * E ⟨x, self_mem_latticeBall R x⟩ + δ * E y := by
    intro y _
    rw [map_add, LinearMap.add_apply, inner_add_right]
    have hhop : ‖⟪ψ, (xxzHopTerm R x y.1 y.2 ((J12 x y.1).re : ℂ)).toEuclideanLin ψ⟫_ℂ‖ ≤
        δ * (E ⟨x, self_mem_latticeBall R x⟩ + E y) := by
      by_cases hyx : y.1 = x
      · have hJ0 : J12 x y.1 = 0 := by rw [hyx, hJ12_diag]
        rw [hJ0, Complex.zero_re, Complex.ofReal_zero, xxzHopTerm_zero, map_zero,
          LinearMap.zero_apply, inner_zero_right, norm_zero]
        exact mul_nonneg hδ0 (add_nonneg (hE_nonneg _) (hE_nonneg _))
      · have hb := norm_inner_xxzHopTerm_le R y.2 hyx ((J12 x y.1).re : ℂ) ψ
        have hc : ‖((J12 x y.1).re : ℂ)‖ ≤ δ := by
          rw [Complex.norm_real]
          exact (Complex.abs_re_le_norm (J12 x y.1)).trans (hJ12 x y.1)
        have hs := add_nonneg (hE_nonneg ⟨x, self_mem_latticeBall R x⟩) (hE_nonneg y)
        exact hb.trans (mul_le_mul_of_nonneg_right hc hs)
    have hising :
        ‖⟪ψ, (xxzIsingTerm R x y.1 y.2 (J3 x y.1).re).toEuclideanLin ψ⟫_ℂ‖ ≤
          δ * E ⟨x, self_mem_latticeBall R x⟩ := by
      have hb := norm_inner_xxzIsingTerm_le R y.2 (J3 x y.1).re ψ
      have hc := (Complex.abs_re_le_norm (J3 x y.1)).trans (hJ3 x y.1)
      exact hb.trans (mul_le_mul_of_nonneg_right hc (hE_nonneg ⟨x, self_mem_latticeBall R x⟩))
    linarith [norm_add_le
      ⟪ψ, (xxzHopTerm R x y.1 y.2 ((J12 x y.1).re : ℂ)).toEuclideanLin ψ⟫_ℂ
      ⟪ψ, (xxzIsingTerm R x y.1 y.2 (J3 x y.1).re).toEuclideanLin ψ⟫_ℂ]
  have h4nδ : 4 * n * δ ≤ a / n := by rw [le_div_iff₀ hn_pos]; nlinarith
  have hnδ0 : 0 ≤ n * δ := mul_nonneg hn_pos.le hδ0
  have hδQ0 : 0 ≤ δ * Q0 := mul_nonneg hδ0 hQ0_nonneg
  calc ‖⟪ψ, (xxzBallTerm R J12 J3 x).toEuclideanLin ψ⟫_ℂ‖
      = ‖∑ y ∈ (latticeBall R x).attach,
          ⟪ψ, (xxzHopTerm R x y.1 y.2 ((J12 x y.1).re : ℂ) +
            xxzIsingTerm R x y.1 y.2 (J3 x y.1).re).toEuclideanLin ψ⟫_ℂ‖ := by
        rw [xxzBallTerm_def, map_sum, LinearMap.sum_apply, inner_sum]
    _ ≤ ∑ y ∈ (latticeBall R x).attach,
          ‖⟪ψ, (xxzHopTerm R x y.1 y.2 ((J12 x y.1).re : ℂ) +
            xxzIsingTerm R x y.1 y.2 (J3 x y.1).re).toEuclideanLin ψ⟫_ℂ‖ :=
        norm_sum_le _ _
    _ ≤ ∑ y ∈ (latticeBall R x).attach,
          (2 * δ * E ⟨x, self_mem_latticeBall R x⟩ + δ * E y) := Finset.sum_le_sum hterm_le
    _ = n * (2 * δ * E ⟨x, self_mem_latticeBall R x⟩) +
          δ * ∑ y ∈ (latticeBall R x).attach, E y := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach, nsmul_eq_mul,
          card_latticeBall_eq R x, ← Finset.mul_sum]
    _ ≤ n * (2 * δ * Q0) + δ * Q0 := by nlinarith
    _ ≤ (4 * n * δ) * Q0 := by nlinarith
    _ ≤ (a / n) * Q0 := mul_le_mul_of_nonneg_right h4nδ hQ0_nonneg

end XXZFormBound

/-! ### 4. Exact Sum Identity Matching `eq:XXZ` -/

section XXZSumIdentity

variable {D : ℕ}

private lemma sum_attach_subset_eq {α E : Type*} [AddCommMonoid E]
    {s t : Finset α} (hst : s ⊆ t) (f : (a : α) → a ∈ t → E)
    (hzero : ∀ a (ha : a ∈ t), a ∉ s → f a ha = 0) :
    ∑ x ∈ s.attach, f x.1 (hst x.2) = ∑ x ∈ t.attach, f x.1 x.2 := by
  classical
  rw [← Finset.sum_filter_of_ne (p := fun x : {a // a ∈ t} ↦ x.1 ∈ s)
    (fun x _ hne ↦ by by_contra hnot; exact hne (hzero x.1 x.2 hnot))]
  exact Finset.sum_bij' (fun x _ ↦ ⟨x.1, hst x.2⟩)
    (fun x hx ↦ ⟨x.1, (Finset.mem_filter.mp hx).2⟩)
    (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, x.2⟩)
    (fun _ _ ↦ Finset.mem_attach _ _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Direct expansion of `V R (xxzBallTerm R J12 J3) Λ` over interior sites `x ∈ Λ°` and neighbors
`y ∈ B_R(x)`. -/
theorem V_xxzBallTerm_eq_interior_sum (R : ℕ) (J12 J3 : Lattice D → Lattice D → ℂ)
    (Λ : Finset (Lattice D)) :
    V R (xxzBallTerm R J12 J3) Λ =
      ∑ x ∈ (regionInterior R Λ).attach,
        ∑ y ∈ (latticeBall R x.1).attach,
          ((((J12 x.1 y.1).re : ℂ) •
              (onSiteTerm (fun _ ↦ sigmaPlus) Λ x.1 (regionInterior_subset R Λ x.2) *
                onSiteTerm (fun _ ↦ sigmaMinus) Λ y.1 ((mem_regionInterior.mp x.2).2 y.2)) +
            ((J12 x.1 y.1).re : ℂ) •
              (onSiteTerm (fun _ ↦ sigmaPlus) Λ y.1 ((mem_regionInterior.mp x.2).2 y.2) *
                onSiteTerm (fun _ ↦ sigmaMinus) Λ x.1 (regionInterior_subset R Λ x.2))) +
            ((J3 x.1 y.1).re : ℂ) •
              (onSiteTerm (fun _ ↦ numberOp) Λ x.1 (regionInterior_subset R Λ x.2) *
                onSiteTerm (fun _ ↦ numberOp) Λ y.1 ((mem_regionInterior.mp x.2).2 y.2))) := by
  rw [V_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [xxzBallTerm_def, map_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [map_add, xxzHopTerm_def, xxzIsingTerm_def, map_add, map_smul, map_smul, map_smul,
    map_mul, map_mul, map_mul, inclusion_onSiteTerm, inclusion_onSiteTerm,
    inclusion_onSiteTerm, inclusion_onSiteTerm, inclusion_onSiteTerm, inclusion_onSiteTerm,
    Complex.star_def, Complex.conj_ofReal]

/-- For interior-supported finite-range self-adjoint couplings (`J12, J3` vanishing outside
`Λ° × B_R(x)`, `J12 x x = 0`, `J12 y x = star (J12 x y)`, `J3 y x = star (J3 x y)`),
`V R (xxzBallTerm R J12 J3) Λ` equals the exact double sum of `eq:XXZ`. -/
theorem V_xxzBallTerm_eq_double_sum (R : ℕ) {J12 J3 : Lattice D → Lattice D → ℂ}
    {Λ : Finset (Lattice D)}
    (hJ12_diag : ∀ x, J12 x x = 0)
    (hJ12_herm : ∀ x y, J12 y x = star (J12 x y))
    (hJ3_herm : ∀ x y, J3 y x = star (J3 x y))
    (hJ12_supp : ∀ x y, J12 x y ≠ 0 → x ∈ regionInterior R Λ ∧ l1Dist x y ≤ R)
    (hJ3_supp : ∀ x y, J3 x y ≠ 0 → x ∈ regionInterior R Λ ∧ l1Dist x y ≤ R) :
    V R (xxzBallTerm R J12 J3) Λ =
      (∑ x ∈ Λ.attach, ∑ y ∈ Λ.attach,
          J12 x.1 y.1 •
            (onSiteTerm (fun _ ↦ sigmaPlus) Λ x.1 x.2 *
                onSiteTerm (fun _ ↦ sigmaMinus) Λ y.1 y.2 +
              onSiteTerm (fun _ ↦ sigmaMinus) Λ x.1 x.2 *
                onSiteTerm (fun _ ↦ sigmaPlus) Λ y.1 y.2)) +
        (∑ x ∈ Λ.attach, ∑ y ∈ Λ.attach,
          J3 x.1 y.1 •
            (onSiteTerm (fun _ ↦ numberOp) Λ x.1 x.2 *
              onSiteTerm (fun _ ↦ numberOp) Λ y.1 y.2)) := by
  rw [V_xxzBallTerm_eq_interior_sum, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  congr 1
  · let T : {z // z ∈ Λ} → {z // z ∈ Λ} → LocalAlg Λ 2 := fun x y ↦
      onSiteTerm (fun _ ↦ sigmaPlus) Λ x.1 x.2 * onSiteTerm (fun _ ↦ sigmaMinus) Λ y.1 y.2 +
        onSiteTerm (fun _ ↦ sigmaMinus) Λ x.1 x.2 * onSiteTerm (fun _ ↦ sigmaPlus) Λ y.1 y.2
    have hhop_re :
        ∑ x ∈ (regionInterior R Λ).attach, ∑ y ∈ (latticeBall R x.1).attach,
            (((J12 x.1 y.1).re : ℂ) •
                (onSiteTerm (fun _ ↦ sigmaPlus) Λ x.1 (regionInterior_subset R Λ x.2) *
                  onSiteTerm (fun _ ↦ sigmaMinus) Λ y.1 ((mem_regionInterior.mp x.2).2 y.2)) +
              ((J12 x.1 y.1).re : ℂ) •
                (onSiteTerm (fun _ ↦ sigmaPlus) Λ y.1 ((mem_regionInterior.mp x.2).2 y.2) *
                  onSiteTerm (fun _ ↦ sigmaMinus) Λ x.1 (regionInterior_subset R Λ x.2))) =
          ∑ x ∈ Λ.attach, ∑ y ∈ Λ.attach, ((J12 x.1 y.1).re : ℂ) • T x y := by
      have hinner : ∀ x : {z // z ∈ regionInterior R Λ},
          ∑ y ∈ (latticeBall R x.1).attach,
              (((J12 x.1 y.1).re : ℂ) •
                  (onSiteTerm (fun _ ↦ sigmaPlus) Λ x.1 (regionInterior_subset R Λ x.2) *
                    onSiteTerm (fun _ ↦ sigmaMinus) Λ y.1 ((mem_regionInterior.mp x.2).2 y.2)) +
                ((J12 x.1 y.1).re : ℂ) •
                  (onSiteTerm (fun _ ↦ sigmaPlus) Λ y.1 ((mem_regionInterior.mp x.2).2 y.2) *
                    onSiteTerm (fun _ ↦ sigmaMinus) Λ x.1 (regionInterior_subset R Λ x.2))) =
            ∑ y ∈ Λ.attach,
              ((J12 x.1 y.1).re : ℂ) • T ⟨x.1, regionInterior_subset R Λ x.2⟩ y := fun x ↦ by
        have hcomm_y : ∀ y ∈ (latticeBall R x.1).attach,
            ((J12 x.1 y.1).re : ℂ) •
                (onSiteTerm (fun _ ↦ sigmaPlus) Λ x.1 (regionInterior_subset R Λ x.2) *
                  onSiteTerm (fun _ ↦ sigmaMinus) Λ y.1 ((mem_regionInterior.mp x.2).2 y.2)) +
              ((J12 x.1 y.1).re : ℂ) •
                (onSiteTerm (fun _ ↦ sigmaPlus) Λ y.1 ((mem_regionInterior.mp x.2).2 y.2) *
                  onSiteTerm (fun _ ↦ sigmaMinus) Λ x.1 (regionInterior_subset R Λ x.2)) =
              ((J12 x.1 y.1).re : ℂ) •
                T ⟨x.1, regionInterior_subset R Λ x.2⟩
                  ⟨y.1, (mem_regionInterior.mp x.2).2 y.2⟩ := by
          intro y _
          dsimp only [T]
          by_cases hyx : y.1 = x.1
          · have h0 : J12 x.1 y.1 = 0 := by rw [hyx, hJ12_diag]
            simp [h0]
          · rw [(commute_onSiteTerm_of_ne ((mem_regionInterior.mp x.2).2 y.2)
              (regionInterior_subset R Λ x.2) hyx sigmaPlus sigmaMinus).eq, ← smul_add]
        rw [Finset.sum_congr rfl fun y hy ↦ hcomm_y y hy]
        exact sum_attach_subset_eq (mem_regionInterior.mp x.2).2
          (fun y hy ↦ ((J12 x.1 y).re : ℂ) • T ⟨x.1, regionInterior_subset R Λ x.2⟩ ⟨y, hy⟩)
          (fun y _ hnot ↦ by
            have h0 : J12 x.1 y = 0 := by
              by_contra hne; exact hnot (mem_latticeBall.mpr (hJ12_supp x.1 y hne).2)
            simp [h0])
      rw [Finset.sum_congr rfl fun x _ ↦ hinner x]
      exact sum_attach_subset_eq (regionInterior_subset R Λ)
        (fun x hx ↦ ∑ y ∈ Λ.attach, ((J12 x y.1).re : ℂ) • T ⟨x, hx⟩ y)
        (fun x _ hnot ↦ Finset.sum_eq_zero fun y _ ↦ by
          have h0 : J12 x y.1 = 0 := by
            by_contra hne; exact hnot (hJ12_supp x y.1 hne).1
          simp [h0])
    rw [hhop_re]
    have hswap :
        ∑ x ∈ Λ.attach, ∑ y ∈ Λ.attach, star (J12 x.1 y.1) • T x y =
          ∑ x ∈ Λ.attach, ∑ y ∈ Λ.attach, J12 x.1 y.1 • T x y := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← hJ12_herm x.1 y.1]
      by_cases hxy : x = y
      · subst hxy; simp [hJ12_diag]
      · have hne : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
        have hT : T y x = T x y := by
          dsimp only [T]
          rw [(commute_onSiteTerm_of_ne x.2 y.2 hne sigmaPlus sigmaMinus).eq,
            (commute_onSiteTerm_of_ne x.2 y.2 hne sigmaMinus sigmaPlus).eq, add_comm]
        rw [hT]
    have hdouble :
        (2 : ℂ) • ∑ x ∈ Λ.attach, ∑ y ∈ Λ.attach, ((J12 x.1 y.1).re : ℂ) • T x y =
          (2 : ℂ) • ∑ x ∈ Λ.attach, ∑ y ∈ Λ.attach, J12 x.1 y.1 • T x y := by
      calc (2 : ℂ) • ∑ x ∈ Λ.attach, ∑ y ∈ Λ.attach, ((J12 x.1 y.1).re : ℂ) • T x y
          = ∑ x ∈ Λ.attach, ∑ y ∈ Λ.attach, (J12 x.1 y.1 + star (J12 x.1 y.1)) • T x y := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [smul_smul]
            congr 1
            exact Complex.ext (by simp; ring) (by simp)
        _ = (∑ x ∈ Λ.attach, ∑ y ∈ Λ.attach, J12 x.1 y.1 • T x y) +
            (∑ x ∈ Λ.attach, ∑ y ∈ Λ.attach, star (J12 x.1 y.1) • T x y) := by
            simp_rw [add_smul, Finset.sum_add_distrib]
        _ = (2 : ℂ) • _ := by rw [hswap, ← two_smul ℂ]
    exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) hdouble
  · have hising_re :
        ∑ x ∈ (regionInterior R Λ).attach, ∑ y ∈ (latticeBall R x.1).attach,
            ((J3 x.1 y.1).re : ℂ) •
              (onSiteTerm (fun _ ↦ numberOp) Λ x.1 (regionInterior_subset R Λ x.2) *
                onSiteTerm (fun _ ↦ numberOp) Λ y.1 ((mem_regionInterior.mp x.2).2 y.2)) =
          ∑ x ∈ Λ.attach, ∑ y ∈ Λ.attach,
            ((J3 x.1 y.1).re : ℂ) •
              (onSiteTerm (fun _ ↦ numberOp) Λ x.1 x.2 *
                onSiteTerm (fun _ ↦ numberOp) Λ y.1 y.2) := by
      have hinner : ∀ x : {z // z ∈ regionInterior R Λ},
          ∑ y ∈ (latticeBall R x.1).attach,
              ((J3 x.1 y.1).re : ℂ) •
                (onSiteTerm (fun _ ↦ numberOp) Λ x.1 (regionInterior_subset R Λ x.2) *
                  onSiteTerm (fun _ ↦ numberOp) Λ y.1 ((mem_regionInterior.mp x.2).2 y.2)) =
            ∑ y ∈ Λ.attach,
              ((J3 x.1 y.1).re : ℂ) •
                (onSiteTerm (fun _ ↦ numberOp) Λ x.1 (regionInterior_subset R Λ x.2) *
                  onSiteTerm (fun _ ↦ numberOp) Λ y.1 y.2) := fun x ↦
        sum_attach_subset_eq (mem_regionInterior.mp x.2).2
          (fun y hy ↦ ((J3 x.1 y).re : ℂ) • (onSiteTerm (fun _ ↦ numberOp) Λ x.1
              (regionInterior_subset R Λ x.2) * onSiteTerm (fun _ ↦ numberOp) Λ y hy))
          (fun y _ hnot ↦ by
            have h0 : J3 x.1 y = 0 := by
              by_contra hne; exact hnot (mem_latticeBall.mpr (hJ3_supp x.1 y hne).2)
            simp [h0])
      rw [Finset.sum_congr rfl fun x _ ↦ hinner x]
      exact sum_attach_subset_eq (regionInterior_subset R Λ)
        (fun x hx ↦ ∑ y ∈ Λ.attach, ((J3 x y.1).re : ℂ) • (onSiteTerm (fun _ ↦ numberOp) Λ x hx *
          onSiteTerm (fun _ ↦ numberOp) Λ y.1 y.2))
        (fun x _ hnot ↦ Finset.sum_eq_zero fun y _ ↦ by
          have h0 : J3 x y.1 = 0 := by
            by_contra hne; exact hnot (hJ3_supp x y.1 hne).1
          simp [h0])
    rw [hising_re]
    have hswap :
        ∑ x ∈ Λ.attach, ∑ y ∈ Λ.attach,
            star (J3 x.1 y.1) •
              (onSiteTerm (fun _ ↦ numberOp) Λ x.1 x.2 *
                onSiteTerm (fun _ ↦ numberOp) Λ y.1 y.2) =
          ∑ x ∈ Λ.attach, ∑ y ∈ Λ.attach,
            J3 x.1 y.1 •
              (onSiteTerm (fun _ ↦ numberOp) Λ x.1 x.2 *
                onSiteTerm (fun _ ↦ numberOp) Λ y.1 y.2) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← hJ3_herm x.1 y.1]
      by_cases hxy : x = y
      · subst hxy; rfl
      · have hne : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
        rw [(commute_onSiteTerm_of_ne x.2 y.2 hne numberOp numberOp).eq]
    have hdouble :
        (2 : ℂ) • ∑ x ∈ Λ.attach, ∑ y ∈ Λ.attach,
            ((J3 x.1 y.1).re : ℂ) •
              (onSiteTerm (fun _ ↦ numberOp) Λ x.1 x.2 *
                onSiteTerm (fun _ ↦ numberOp) Λ y.1 y.2) =
          (2 : ℂ) • ∑ x ∈ Λ.attach, ∑ y ∈ Λ.attach,
            J3 x.1 y.1 •
              (onSiteTerm (fun _ ↦ numberOp) Λ x.1 x.2 *
                onSiteTerm (fun _ ↦ numberOp) Λ y.1 y.2) := by
      calc (2 : ℂ) • ∑ x ∈ Λ.attach, ∑ y ∈ Λ.attach,
              ((J3 x.1 y.1).re : ℂ) •
                (onSiteTerm (fun _ ↦ numberOp) Λ x.1 x.2 *
                  onSiteTerm (fun _ ↦ numberOp) Λ y.1 y.2)
          = ∑ x ∈ Λ.attach, ∑ y ∈ Λ.attach,
              (J3 x.1 y.1 + star (J3 x.1 y.1)) •
                (onSiteTerm (fun _ ↦ numberOp) Λ x.1 x.2 *
                  onSiteTerm (fun _ ↦ numberOp) Λ y.1 y.2) := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [smul_smul]
            congr 1
            exact Complex.ext (by simp; ring) (by simp)
        _ = (∑ x ∈ Λ.attach, ∑ y ∈ Λ.attach,
              J3 x.1 y.1 •
                (onSiteTerm (fun _ ↦ numberOp) Λ x.1 x.2 *
                  onSiteTerm (fun _ ↦ numberOp) Λ y.1 y.2)) +
            (∑ x ∈ Λ.attach, ∑ y ∈ Λ.attach,
              star (J3 x.1 y.1) •
                (onSiteTerm (fun _ ↦ numberOp) Λ x.1 x.2 *
                  onSiteTerm (fun _ ↦ numberOp) Λ y.1 y.2)) := by
            simp_rw [add_smul, Finset.sum_add_distrib]
        _ = (2 : ℂ) • _ := by rw [hswap, ← two_smul ℂ]
    exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) hdouble

end XXZSumIdentity

/-! ### 5. Concrete Non-Commuting Disordered 1D XXZ Witness and Main Theorem Instantiation -/

section XXZConcreteWitness

/-- The site `n ∈ ℤ` viewed as a point in the 1D lattice `Lattice 1 = Fin 1 → ℤ`. -/
def site1D (n : ℤ) : Lattice 1 :=
  fun _ ↦ n

@[simp]
theorem site1D_apply (n : ℤ) (i : Fin 1) : site1D n i = n :=
  (rfl)

/-- Distance formula `l1Dist (site1D m) (site1D n) = (m - n).natAbs`. -/
theorem l1Dist_site1D (m n : ℤ) : l1Dist (site1D m) (site1D n) = (m - n).natAbs := by
  rw [l1Dist_def, Fin.sum_univ_one]; rfl

/-- The 3-site 1D chain region `Λ = {0, 1, 2}`. -/
def xxzChainRegion : Finset (Lattice 1) :=
  {site1D 0, site1D 1, site1D 2}

/-- The 2-site 1D chain subregion `Λ' = {0, 1} ⊆ Λ`. -/
def xxzChainSubregion : Finset (Lattice 1) :=
  {site1D 0, site1D 1}

/-- Nontrivial on-site disorder configuration on `ℤ` with `ω(0) = 0`, `ω(1) = 1/2`, `ω(2) = 1`. -/
noncomputable def xxzChainOmega (x : Lattice 1) : ℝ :=
  if x 0 = 0 then 0 else if x 0 = 1 then 1 / 2 else 1

/-- Definitional expansion of `xxzChainOmega`. -/
theorem xxzChainOmega_def (x : Lattice 1) :
    xxzChainOmega x = if x 0 = 0 then 0 else if x 0 = 1 then 1 / 2 else 1 :=
  (rfl)

/-- Explicit strictly positive coupling strength `δ = docA 1 2 1 / 36` guaranteeing the relative
form-bound threshold for `D = 1, R = 1, q = 2`. -/
noncomputable def xxzChainDelta : ℝ :=
  docA 1 2 1 / 36

/-- Definitional expansion of `xxzChainDelta`. -/
theorem xxzChainDelta_def : xxzChainDelta = docA 1 2 1 / 36 :=
  (rfl)

/-- Nearest-neighbor hopping coupling `J₁₂(x, y) = δ` if `d(x, y) = 1`, else `0`. -/
def xxzChainJ12 (δ : ℝ) (x y : Lattice 1) : ℂ :=
  if l1Dist x y = 1 then (δ : ℂ) else 0

/-- Nearest-neighbor Ising coupling `J₃(x, y) = δ` if `d(x, y) = 1`, else `0`. -/
def xxzChainJ3 (δ : ℝ) (x y : Lattice 1) : ℂ :=
  if l1Dist x y = 1 then (δ : ℂ) else 0

/-- Disordered 1D XXZ on-site terms `h_x = (1 + ω_x) 𝒩` (`λ = 1`). -/
noncomputable def xxzChainH0 : Lattice 1 → Matrix (Fin 2) (Fin 2) ℂ :=
  xxzOnSite 1 xxzChainOmega

/-- Disordered 1D XXZ local ball interactions with `R = 1` and nearest-neighbor strength
`xxzChainDelta`. -/
noncomputable def xxzChainV : (x : Lattice 1) → LocalAlg (latticeBall 1 x) 2 :=
  xxzBallTerm 1 (xxzChainJ12 xxzChainDelta) (xxzChainJ3 xxzChainDelta)

private lemma site1D_injective : Function.Injective site1D := fun _ _ h ↦
  congrFun h 0

private lemma latticeBall_one_site1D (n : ℤ) :
    latticeBall 1 (site1D n) = {site1D (n - 1), site1D n, site1D (n + 1)} := by
  ext y
  have hy_eq : y = site1D (y 0) := funext fun i ↦ by fin_cases i; rfl
  rw [hy_eq, mem_latticeBall, l1Dist_site1D]
  simp only [Finset.mem_insert, Finset.mem_singleton, site1D_injective.eq_iff]
  omega

/-- The radius-1 ball in `ℤ¹` has cardinality `3`. -/
theorem card_latticeBall_one_dim1 : #(latticeBall 1 (0 : Lattice 1)) = 3 := by
  have h0 : (0 : Lattice 1) = site1D 0 := funext fun i ↦ by fin_cases i; rfl
  rw [h0, latticeBall_one_site1D]
  have h01 : site1D (-1) ≠ site1D 0 := fun h ↦ by have := site1D_injective h; omega
  have h02 : site1D (-1) ≠ site1D 1 := fun h ↦ by have := site1D_injective h; omega
  have h12 : site1D 0 ≠ site1D 1 := fun h ↦ by have := site1D_injective h; omega
  norm_num [Finset.card_insert_of_notMem, h01, h02, h12]

/-- The 1-interior of `Λ = {0, 1, 2}` is the singleton `{1}`. -/
theorem regionInterior_xxzChainRegion : regionInterior 1 xxzChainRegion = {site1D 1} := by
  have hball1 : latticeBall 1 (site1D 1) = xxzChainRegion := by
    rw [latticeBall_one_site1D, xxzChainRegion]; norm_num
  ext x
  simp only [mem_regionInterior, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hsub⟩
    simp only [xxzChainRegion, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · have hmem : site1D (-1) ∈ xxzChainRegion :=
        hsub (mem_latticeBall.mpr (by rw [l1Dist_site1D]; decide))
      simp only [xxzChainRegion, Finset.mem_insert, Finset.mem_singleton,
        site1D_injective.eq_iff] at hmem
      omega
    · rfl
    · have hmem : site1D 3 ∈ xxzChainRegion :=
        hsub (mem_latticeBall.mpr (by rw [l1Dist_site1D]; decide))
      simp only [xxzChainRegion, Finset.mem_insert, Finset.mem_singleton,
        site1D_injective.eq_iff] at hmem
      omega
  · rintro rfl
    exact ⟨by simp [xxzChainRegion], by rw [hball1]⟩

private lemma trace_three_onSiteTerm {Λ : Finset (Lattice 1)} {x₀ x₁ x₂ : Lattice 1}
    (hΛ : Λ = {x₀, x₁, x₂}) (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂)
    (hx₀ : x₀ ∈ Λ) (hx₁ : x₁ ∈ Λ) (hx₂ : x₂ ∈ Λ) (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    (onSiteTerm (fun _ ↦ A) Λ x₀ hx₀ * onSiteTerm (fun _ ↦ B) Λ x₁ hx₁ *
      onSiteTerm (fun _ ↦ C) Λ x₂ hx₂).trace = A.trace * B.trace * C.trace := by
  subst hΛ
  let S : Finset (Lattice 1) := {x₀, x₁}
  have hS : S ⊆ {x₀, x₁, x₂} := by
    intro z hz; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
  have h2 : {x₂} ⊆ ({x₀, x₁, x₂} : Finset (Lattice 1)) := Finset.singleton_subset_iff.mpr hx₂
  have hdS2 : Disjoint S {x₂} := by
    rw [Finset.disjoint_singleton_right]; simp [S, h02.symm, h12.symm]
  have hU : S ∪ {x₂} = {x₀, x₁, x₂} := by
    ext z; simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have h0S : {x₀} ⊆ S := Finset.singleton_subset_iff.mpr (by simp [S])
  have h1S : {x₁} ⊆ S := Finset.singleton_subset_iff.mpr (by simp [S])
  have hleft :
      onSiteTerm (fun _ ↦ A) {x₀, x₁, x₂} x₀ hx₀ * onSiteTerm (fun _ ↦ B) {x₀, x₁, x₂} x₁ hx₁ =
        TauCeti.QuantumSpin.inclusion hS
          (TauCeti.QuantumSpin.inclusion h0S (siteOp x₀ A) *
            TauCeti.QuantumSpin.inclusion h1S (siteOp x₁ B)) := by
    rw [map_mul, TauCeti.QuantumSpin.inclusion_inclusion, TauCeti.QuantumSpin.inclusion_inclusion,
      onSiteTerm_def, onSiteTerm_def]
  rw [hleft, onSiteTerm_def (fun _ ↦ C), trace_inclusion_mul_inclusion_of_disjoint hS h2 hdS2 hU,
    trace_inclusion_mul_inclusion_of_disjoint h0S h1S (Finset.disjoint_singleton.mpr h01)
      (by ext z; simp [S]),
    trace_siteOp, trace_siteOp, trace_siteOp]

private lemma comm_H0_hop {Λ : Finset (Lattice 1)} (c : Lattice 1 → ℂ)
    {a b : Lattice 1} (ha : a ∈ Λ) (hb : b ∈ Λ) (hab : a ≠ b) :
    let Hdiag := ∑ z ∈ Λ.attach, c z.1 • onSiteTerm (fun _ ↦ numberOp) Λ z.1 z.2
    let T := onSiteTerm (fun _ ↦ sigmaPlus) Λ a ha * onSiteTerm (fun _ ↦ sigmaMinus) Λ b hb
    Hdiag * T - T * Hdiag = (c b - c a) • T := by
  intro Hdiag T
  have hNP : numberOp * sigmaPlus = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hPN : sigmaPlus * numberOp = sigmaPlus := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hNM : numberOp * sigmaMinus = sigmaMinus := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hMN : sigmaMinus * numberOp = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hzeroTerm : ∀ (w : Lattice 1) (hw : w ∈ Λ),
      onSiteTerm (fun _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℂ)) Λ w hw = 0 := fun w hw ↦ by
    rw [onSiteTerm_def, siteOp_zero, map_zero]
  have hterm : ∀ z : {w // w ∈ Λ},
      (c z.1 • onSiteTerm (fun _ ↦ numberOp) Λ z.1 z.2) * T -
        T * (c z.1 • onSiteTerm (fun _ ↦ numberOp) Λ z.1 z.2) =
      (if z.1 = a then -c a else if z.1 = b then c b else 0) • T := fun z ↦ by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    by_cases hza : z.1 = a
    · have hza' : z = ⟨a, ha⟩ := Subtype.ext hza
      subst hza'
      have h1 : onSiteTerm (fun _ ↦ numberOp) Λ a ha * T = 0 := by
        dsimp only [T]
        rw [← mul_assoc, onSiteTerm_const_mul, hNP, hzeroTerm, zero_mul]
      have h2 : T * onSiteTerm (fun _ ↦ numberOp) Λ a ha = T := by
        dsimp only [T]
        rw [mul_assoc, (commute_onSiteTerm_of_ne hb ha hab.symm sigmaMinus numberOp).eq,
          ← mul_assoc, onSiteTerm_const_mul, hPN]
      simp [h1, h2]
    · by_cases hzb : z.1 = b
      · have hzb' : z = ⟨b, hb⟩ := Subtype.ext hzb
        subst hzb'
        have h1 : onSiteTerm (fun _ ↦ numberOp) Λ b hb * T = T := by
          dsimp only [T]
          rw [← mul_assoc, (commute_onSiteTerm_of_ne hb ha hab.symm numberOp sigmaPlus).eq,
            mul_assoc, onSiteTerm_const_mul, hNM]
        have h2 : T * onSiteTerm (fun _ ↦ numberOp) Λ b hb = 0 := by
          dsimp only [T]
          rw [mul_assoc, onSiteTerm_const_mul, hMN, hzeroTerm, mul_zero]
        simp [h1, h2, hza]
      · have hcomm : onSiteTerm (fun _ ↦ numberOp) Λ z.1 z.2 * T =
            T * onSiteTerm (fun _ ↦ numberOp) Λ z.1 z.2 := by
          dsimp only [T]
          rw [← mul_assoc, (commute_onSiteTerm_of_ne z.2 ha hza numberOp sigmaPlus).eq,
            mul_assoc, (commute_onSiteTerm_of_ne z.2 hb hzb numberOp sigmaMinus).eq, ← mul_assoc]
        simp [hcomm, hza, hzb]
  dsimp only [Hdiag]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun z _ ↦ hterm z, ← Finset.sum_smul]
  congr 1
  have hsplit : ∀ z : {w // w ∈ Λ},
      (if z.1 = a then -c a else if z.1 = b then c b else 0) =
        (if z = ⟨a, ha⟩ then -c a else 0) + (if z = ⟨b, hb⟩ then c b else 0) := fun z ↦ by
    by_cases hza : z = ⟨a, ha⟩
    · subst hza; simp [hab]
    · have hza' : z.1 ≠ a := fun h ↦ hza (Subtype.ext h)
      by_cases hzb : z = ⟨b, hb⟩
      · subst hzb; simp [hab.symm]
      · have hzb' : z.1 ≠ b := fun h ↦ hzb (Subtype.ext h)
        simp [hza, hza', hzb, hzb']
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp [sub_eq_add_neg, add_comm]

private lemma comm_H0_ising {Λ : Finset (Lattice 1)} (c : Lattice 1 → ℂ)
    {a b : Lattice 1} (ha : a ∈ Λ) (hb : b ∈ Λ) :
    let Hdiag := ∑ z ∈ Λ.attach, c z.1 • onSiteTerm (fun _ ↦ numberOp) Λ z.1 z.2
    let T := onSiteTerm (fun _ ↦ numberOp) Λ a ha * onSiteTerm (fun _ ↦ numberOp) Λ b hb
    Hdiag * T - T * Hdiag = 0 := by
  intro Hdiag T
  have hcommN : ∀ (u v : Lattice 1) (hu : u ∈ Λ) (hv : v ∈ Λ),
      onSiteTerm (fun _ ↦ numberOp) Λ u hu * onSiteTerm (fun _ ↦ numberOp) Λ v hv =
        onSiteTerm (fun _ ↦ numberOp) Λ v hv * onSiteTerm (fun _ ↦ numberOp) Λ u hu := by
    intro u v hu hv
    by_cases huv : u = v
    · subst huv; rfl
    · exact (commute_onSiteTerm_of_ne hu hv huv numberOp numberOp).eq
  dsimp only [Hdiag]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
  have h : onSiteTerm (fun _ ↦ numberOp) Λ z.1 z.2 * T =
      T * onSiteTerm (fun _ ↦ numberOp) Λ z.1 z.2 := by
    dsimp only [T]
    rw [← mul_assoc, hcommN z.1 a z.2 ha, mul_assoc, hcommN z.1 b z.2 hb, ← mul_assoc]
  rw [h, sub_self, smul_zero]

/-- The disordered 1D XXZ Hamiltonian is genuinely non-commuting: `H⁰_Λ V_Λ ≠ V_Λ H⁰_Λ`. -/
theorem xxzChain_H0_mul_V_ne :
    H0 xxzChainH0 xxzChainRegion * V 1 xxzChainV xxzChainRegion ≠
      V 1 xxzChainV xxzChainRegion * H0 xxzChainH0 xxzChainRegion := by
  set Λ := xxzChainRegion
  set x₀ := site1D 0
  set x₁ := site1D 1
  set x₂ := site1D 2
  set δ := xxzChainDelta
  have h01 : x₀ ≠ x₁ := fun h ↦ by have := site1D_injective h; omega
  have h02 : x₀ ≠ x₂ := fun h ↦ by have := site1D_injective h; omega
  have h12 : x₁ ≠ x₂ := fun h ↦ by have := site1D_injective h; omega
  have hx₀ : x₀ ∈ Λ := by simp [Λ, xxzChainRegion, x₀]
  have hx₁ : x₁ ∈ Λ := by simp [Λ, xxzChainRegion, x₁]
  have hx₂ : x₂ ∈ Λ := by simp [Λ, xxzChainRegion, x₂]
  set P0 := onSiteTerm (fun _ ↦ sigmaPlus) Λ x₀ hx₀
  set P1 := onSiteTerm (fun _ ↦ sigmaPlus) Λ x₁ hx₁
  set P2 := onSiteTerm (fun _ ↦ sigmaPlus) Λ x₂ hx₂
  set M0 := onSiteTerm (fun _ ↦ sigmaMinus) Λ x₀ hx₀
  set M1 := onSiteTerm (fun _ ↦ sigmaMinus) Λ x₁ hx₁
  set M2 := onSiteTerm (fun _ ↦ sigmaMinus) Λ x₂ hx₂
  set N0 := onSiteTerm (fun _ ↦ numberOp) Λ x₀ hx₀
  set N1 := onSiteTerm (fun _ ↦ numberOp) Λ x₁ hx₁
  set N2 := onSiteTerm (fun _ ↦ numberOp) Λ x₂ hx₂
  let c : Lattice 1 → ℂ := fun z ↦ ((1 + 1 * xxzChainOmega z : ℝ) : ℂ)
  have hH0_eq : H0 xxzChainH0 Λ =
      ∑ z ∈ Λ.attach, c z.1 • onSiteTerm (fun _ ↦ numberOp) Λ z.1 z.2 := by
    rw [H0_def]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [onSiteTerm_def, onSiteTerm_def, xxzChainH0, xxzOnSite_def, siteOp_smul, map_smul]
  have hc0 : c x₀ = 1 := by simp [c, xxzChainOmega_def, x₀]
  have hc1 : c x₁ = 3 / 2 := by simp [c, xxzChainOmega_def, x₁]; norm_num
  have hc2 : c x₂ = 2 := by simp [c, xxzChainOmega_def, x₂]; norm_num
  have hV_eq : V 1 xxzChainV Λ =
      (δ : ℂ) • (P1 * M0) + (δ : ℂ) • (P0 * M1) + (δ : ℂ) • (N1 * N0) +
        ((δ : ℂ) • (P1 * M2) + (δ : ℂ) • (P2 * M1) + (δ : ℂ) • (N1 * N2)) := by
    rw [xxzChainV, V_xxzBallTerm_eq_interior_sum]
    have hint : (regionInterior 1 Λ).attach =
        {⟨x₁, regionInterior_xxzChainRegion.symm ▸ Finset.mem_singleton_self x₁⟩} := by
      ext ⟨z, hz⟩
      simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      exact Finset.mem_singleton.mp (regionInterior_xxzChainRegion ▸ hz)
    rw [hint, Finset.sum_singleton]
    have hball_att : (latticeBall 1 x₁).attach =
        {⟨x₀, by rw [latticeBall_one_site1D]; simp [x₀]⟩,
         ⟨x₁, self_mem_latticeBall 1 x₁⟩,
         ⟨x₂, by rw [latticeBall_one_site1D]; simp [x₂]⟩} := by
      ext ⟨z, hz⟩
      simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
        true_iff]
      rw [latticeBall_one_site1D] at hz
      simpa [x₀, x₁, x₂] using hz
    rw [hball_att, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · have hd10 : l1Dist x₁ x₀ = 1 := by rw [l1Dist_site1D]; decide
      have hd11 : l1Dist x₁ x₁ = 0 := l1Dist_self x₁
      have hd12 : l1Dist x₁ x₂ = 1 := by rw [l1Dist_site1D]; decide
      simp only [xxzChainJ12, xxzChainJ3, hd10, hd11, hd12, ↓reduceIte, zero_ne_one, zero_smul,
        Complex.zero_re, Complex.ofReal_zero, add_zero, Complex.ofReal_re, zero_add]
      rfl
    · simp [h12]
    · simp [h01, h02]
  have hcomm_eq :
      H0 xxzChainH0 Λ * V 1 xxzChainV Λ - V 1 xxzChainV Λ * H0 xxzChainH0 Λ =
        ((δ : ℂ) / 2) • (-(P1 * M0) + P0 * M1 + P1 * M2 - P2 * M1) := by
    rw [hH0_eq, hV_eq]
    have hsplit : ∀ (X Y : LocalAlg Λ 2),
        (∑ z ∈ Λ.attach, c z.1 • onSiteTerm (fun _ ↦ numberOp) Λ z.1 z.2) * (X + Y) -
          (X + Y) * (∑ z ∈ Λ.attach, c z.1 • onSiteTerm (fun _ ↦ numberOp) Λ z.1 z.2) =
        ((∑ z ∈ Λ.attach, c z.1 • onSiteTerm (fun _ ↦ numberOp) Λ z.1 z.2) * X -
          X * (∑ z ∈ Λ.attach, c z.1 • onSiteTerm (fun _ ↦ numberOp) Λ z.1 z.2)) +
        ((∑ z ∈ Λ.attach, c z.1 • onSiteTerm (fun _ ↦ numberOp) Λ z.1 z.2) * Y -
          Y * (∑ z ∈ Λ.attach, c z.1 • onSiteTerm (fun _ ↦ numberOp) Λ z.1 z.2)) := fun _ _ ↦ by
      simp only [mul_add, add_mul]; abel
    have hsm : ∀ (r : ℂ) (X : LocalAlg Λ 2),
        (∑ z ∈ Λ.attach, c z.1 • onSiteTerm (fun _ ↦ numberOp) Λ z.1 z.2) * (r • X) -
          (r • X) * (∑ z ∈ Λ.attach, c z.1 • onSiteTerm (fun _ ↦ numberOp) Λ z.1 z.2) =
        r • ((∑ z ∈ Λ.attach, c z.1 • onSiteTerm (fun _ ↦ numberOp) Λ z.1 z.2) * X -
          X * (∑ z ∈ Λ.attach, c z.1 • onSiteTerm (fun _ ↦ numberOp) Λ z.1 z.2)) := fun _ _ ↦ by
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    rw [hsplit, hsplit, hsplit, hsplit, hsplit, hsm, hsm, hsm, hsm, hsm, hsm,
      comm_H0_hop c hx₁ hx₀ h01.symm, comm_H0_hop c hx₀ hx₁ h01,
      comm_H0_hop c hx₁ hx₂ h12, comm_H0_hop c hx₂ hx₁ h12.symm,
      comm_H0_ising c hx₁ hx₀, comm_H0_ising c hx₁ hx₂, hc0, hc1, hc2]
    module
  intro heq
  have hzero : ((H0 xxzChainH0 Λ * V 1 xxzChainV Λ -
      V 1 xxzChainV Λ * H0 xxzChainH0 Λ) * (P0 * M1)).trace = 0 := by
    rw [heq, sub_self, zero_mul, Matrix.trace_zero]
  have hPP : sigmaPlus * sigmaPlus = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hMM : sigmaMinus * sigmaMinus = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hΛ_eq : Λ = {x₀, x₁, x₂} := rfl
  have htr1 : ((P1 * M0) * (P0 * M1)).trace = 2 := by
    have hrearr : (P1 * M0) * (P0 * M1) =
        onSiteTerm (fun _ ↦ sigmaMinus * sigmaPlus) Λ x₀ hx₀ *
          onSiteTerm (fun _ ↦ sigmaPlus * sigmaMinus) Λ x₁ hx₁ *
          onSiteTerm (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) Λ x₂ hx₂ := by
      have c1 := (commute_onSiteTerm_of_ne hx₁ hx₀ h01.symm sigmaPlus sigmaMinus).eq
      have c2 := (commute_onSiteTerm_of_ne hx₁ hx₀ h01.symm sigmaPlus sigmaPlus).eq
      rw [onSiteTerm_def (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)), siteOp_one, map_one, mul_one,
        ← onSiteTerm_const_mul, ← onSiteTerm_const_mul]
      calc (P1 * M0) * (P0 * M1) = (M0 * P1) * (P0 * M1) := by rw [c1]
        _ = M0 * ((P1 * P0) * M1) := by simp only [mul_assoc]
        _ = M0 * ((P0 * P1) * M1) := by rw [c2]
        _ = (M0 * P0) * (P1 * M1) := by simp only [mul_assoc]
    rw [hrearr, trace_three_onSiteTerm hΛ_eq h01 h02 h12 hx₀ hx₁ hx₂]
    have h1 : (sigmaMinus * sigmaPlus).trace = 1 := by
      simp [Matrix.trace, Matrix.diag]
    have h2 : (sigmaPlus * sigmaMinus).trace = 1 := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    have h3 : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by
      simp [Matrix.trace, Matrix.diag]
    rw [h1, h2, h3]; ring
  have htr2 : ((P0 * M1) * (P0 * M1)).trace = 0 := by
    have c1 := (commute_onSiteTerm_of_ne hx₁ hx₀ h01.symm sigmaMinus sigmaPlus).eq
    have hsq : P0 * P0 = 0 := by
      rw [onSiteTerm_const_mul, hPP, onSiteTerm_def, siteOp_zero, map_zero]
    have h0 : (P0 * M1) * (P0 * M1) = 0 := by
      calc (P0 * M1) * (P0 * M1) = P0 * ((M1 * P0) * M1) := by simp only [mul_assoc]
        _ = P0 * ((P0 * M1) * M1) := by rw [c1]
        _ = (P0 * P0) * (M1 * M1) := by simp only [mul_assoc]
        _ = 0 := by rw [hsq, zero_mul]
    rw [h0, Matrix.trace_zero]
  have htr3 : ((P1 * M2) * (P0 * M1)).trace = 0 := by
    have hrearr : (P1 * M2) * (P0 * M1) =
        onSiteTerm (fun _ ↦ sigmaPlus) Λ x₀ hx₀ *
          onSiteTerm (fun _ ↦ sigmaPlus * sigmaMinus) Λ x₁ hx₁ *
          onSiteTerm (fun _ ↦ sigmaMinus) Λ x₂ hx₂ := by
      have c1 := (commute_onSiteTerm_of_ne hx₂ hx₀ h02.symm sigmaMinus sigmaPlus).eq
      have c2 := (commute_onSiteTerm_of_ne hx₁ hx₀ h01.symm sigmaPlus sigmaPlus).eq
      have c3 := (commute_onSiteTerm_of_ne hx₂ hx₁ h12.symm sigmaMinus sigmaMinus).eq
      rw [← onSiteTerm_const_mul]
      calc (P1 * M2) * (P0 * M1) = P1 * ((M2 * P0) * M1) := by simp only [mul_assoc]
        _ = P1 * ((P0 * M2) * M1) := by rw [c1]
        _ = (P1 * P0) * (M2 * M1) := by simp only [mul_assoc]
        _ = (P0 * P1) * (M1 * M2) := by rw [c2, c3]
        _ = P0 * (P1 * M1) * M2 := by simp only [mul_assoc]
    rw [hrearr, trace_three_onSiteTerm hΛ_eq h01 h02 h12 hx₀ hx₁ hx₂]
    have htrP : sigmaPlus.trace = 0 := by simp [Matrix.trace, Matrix.diag]
    rw [htrP, zero_mul, zero_mul]
  have htr4 : ((P2 * M1) * (P0 * M1)).trace = 0 := by
    have c1 := (commute_onSiteTerm_of_ne hx₁ hx₀ h01.symm sigmaMinus sigmaPlus).eq
    have hsq : M1 * M1 = 0 := by
      rw [onSiteTerm_const_mul, hMM, onSiteTerm_def, siteOp_zero, map_zero]
    have h0 : (P2 * M1) * (P0 * M1) = 0 := by
      calc (P2 * M1) * (P0 * M1) = P2 * ((M1 * P0) * M1) := by simp only [mul_assoc]
        _ = P2 * ((P0 * M1) * M1) := by rw [c1]
        _ = P2 * (P0 * (M1 * M1)) := by simp only [mul_assoc]
        _ = 0 := by rw [hsq, mul_zero, mul_zero]
    rw [h0, Matrix.trace_zero]
  rw [hcomm_eq, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul] at hzero
  have htr_rhs : ((-(P1 * M0) + P0 * M1 + P1 * M2 - P2 * M1) * (P0 * M1)).trace = -2 := by
    simp only [sub_mul, add_mul, neg_mul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_neg,
      htr1, htr2, htr3, htr4]
    ring
  rw [htr_rhs] at hzero
  have hδc : (δ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_pos (docA_mem_Ioo 1 2 1).1 (by norm_num)).ne'
  exact hδc (by linear_combination -hzero)

/-- Every site of the disordered 1D XXZ chain satisfies `IsGappedOnSite`. -/
theorem isGappedOnSite_xxzChainH0 (x : Lattice 1) : IsGappedOnSite (xxzChainH0 x) :=
  isGappedOnSite_xxzOnSite zero_le_one (by rw [xxzChainOmega_def]; split_ifs <;> norm_num)

/-- The disordered 1D XXZ chain interaction satisfies the explicit relative form-bound threshold
`docA 1 2 1`. -/
theorem isRelFormBounded_xxzChainV_docA :
    IsRelFormBounded 1 xxzChainH0 xxzChainV (docA 1 2 1) := by
  have hδ_pos : 0 < xxzChainDelta := div_pos (docA_mem_Ioo 1 2 1).1 (by norm_num)
  have hω : ∀ z : Lattice 1, xxzChainOmega z ∈ Set.Icc (0 : ℝ) 1 := fun z ↦ by
    rw [xxzChainOmega_def]; split_ifs <;> norm_num
  have hJ : ∀ x y : Lattice 1, ‖xxzChainJ12 xxzChainDelta x y‖ ≤ xxzChainDelta := fun x y ↦ by
    dsimp only [xxzChainJ12]
    split_ifs
    · rw [Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    · rw [norm_zero]; exact hδ_pos.le
  refine isRelFormBounded_xxz 1 zero_le_one hω hJ hJ (fun x ↦ by simp [xxzChainJ12]) ?_
  rw [card_latticeBall_one_dim1, xxzChainDelta_def]; push_cast; linarith

/-- Intended-domain non-vacuity witness: the concrete non-commuting disordered 1D XXZ chain
(`D = 1, R = 1, q = 2`, `Λ = {0, 1, 2}`, `Λ' = {0, 1}`, `X = {0}`, `Y = {2}`,
`W = σ³_0`, nontrivial disorder `ω(0) = 0, ω(1) = 1/2, ω(2) = 1`, `λ = 1`, `δ = docA 1 2 1 / 36`)
jointly satisfies every hypothesis of `thm_DoC_explicit`, `thm_LI_explicit`, and
`thm_LPPL_explicit`. -/
theorem xxz_nonvacuity_witness :
    0 < xxzChainDelta ∧
      xxzChainOmega (site1D 0) = 0 ∧
      xxzChainOmega (site1D 1) = 1 / 2 ∧
      xxzChainOmega (site1D 2) = 1 ∧
      H0 xxzChainH0 xxzChainRegion * V 1 xxzChainV xxzChainRegion ≠
        V 1 xxzChainV xxzChainRegion * H0 xxzChainH0 xxzChainRegion ∧
      (∀ x, IsGappedOnSite (xxzChainH0 x)) ∧
      IsRelFormBounded 1 xxzChainH0 xxzChainV (docA 1 2 1) ∧
      IsRelFormBounded 1 xxzChainH0 xxzChainV (liA 1 2 1) ∧
      IsRelFormBounded 1 xxzChainH0 xxzChainV (lpplA 1 2 1) ∧
      xxzChainSubregion ⊆ xxzChainRegion ∧
      ({site1D 0} : Finset (Lattice 1)) ⊆ xxzChainSubregion ∧
      ({site1D 2} : Finset (Lattice 1)) ⊆ xxzChainRegion ∧
      IsRConnected 1 ({site1D 0} : Finset (Lattice 1)) ∧
      IsRConnected 1 ({site1D 2} : Finset (Lattice 1)) ∧
      (siteOp (site1D 0) pauli3).IsHermitian ∧
      setDist (({site1D 0} : Finset (Lattice 1)) : Set (Lattice 1))
        (({site1D 2} : Finset (Lattice 1)) : Set (Lattice 1)) = 2 := by
  have hdist : setDist (({site1D 0} : Finset (Lattice 1)) : Set (Lattice 1))
      (({site1D 2} : Finset (Lattice 1)) : Set (Lattice 1)) = 2 := by
    rw [setDist_def]
    have hset : {d : ℕ | ∃ x ∈ (({site1D 0} : Finset (Lattice 1)) : Set (Lattice 1)),
        ∃ y ∈ (({site1D 2} : Finset (Lattice 1)) : Set (Lattice 1)), l1Dist x y = d} = {2} := by
      ext d
      simp only [Finset.coe_singleton, Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left]
      rw [l1Dist_site1D]; constructor <;> intro h <;> omega
    rw [hset, csInf_singleton]
  refine ⟨div_pos (docA_mem_Ioo 1 2 1).1 (by norm_num),
    by simp [xxzChainOmega_def], by simp [xxzChainOmega_def], by simp [xxzChainOmega_def],
    xxzChain_H0_mul_V_ne, isGappedOnSite_xxzChainH0, isRelFormBounded_xxzChainV_docA,
    by rw [liA_def, ← docA_def]; exact isRelFormBounded_xxzChainV_docA,
    by rw [lpplA_def, ← docA_def]; exact isRelFormBounded_xxzChainV_docA,
    by intro z hz; simp only [xxzChainSubregion, xxzChainRegion, Finset.mem_insert,
      Finset.mem_singleton] at hz ⊢; tauto,
    by simp [xxzChainSubregion], by simp [xxzChainRegion],
    isRConnected_singleton 1 (site1D 0), isRConnected_singleton 1 (site1D 2),
    isHermitian_siteOp (site1D 0) isHermitian_pauli3, hdist⟩

/-- The concrete non-commuting disordered 1D XXZ chain (`xxzChainH0`, `xxzChainV`) explicitly
satisfies the uniform-in-temperature decay of correlations (`thm_DoC_explicit`), local
indistinguishability (`thm_LI_explicit`), and local-perturbations-perturb-locally
(`thm_LPPL_explicit`) bounds for all `β ≥ 0`. -/
theorem xxz_satisfies_DoC_LI_LPPL :
    (∀ (Λ : Finset (Lattice 1)) (β : ℝ), 0 ≤ β →
      ∀ (X Y : Finset (Lattice 1)) (hX : X ⊆ Λ) (hY : Y ⊆ Λ),
        IsRConnected 1 X → IsRConnected 1 Y →
        ∀ (A : LocalAlg X 2) (B : LocalAlg Y 2),
          ‖gibbsExp 1 xxzChainH0 xxzChainV Λ
                (isHermitian_H (fun x ↦ (isGappedOnSite_xxzChainH0 x).isHermitian)
                  isRelFormBounded_xxzChainV_docA.isHermitian Λ) β
                (TauCeti.QuantumSpin.inclusion hX A * TauCeti.QuantumSpin.inclusion hY B) -
              gibbsExp 1 xxzChainH0 xxzChainV Λ
                (isHermitian_H (fun x ↦ (isGappedOnSite_xxzChainH0 x).isHermitian)
                  isRelFormBounded_xxzChainV_docA.isHermitian Λ) β
                (TauCeti.QuantumSpin.inclusion hX A) *
              gibbsExp 1 xxzChainH0 xxzChainV Λ
                (isHermitian_H (fun x ↦ (isGappedOnSite_xxzChainH0 x).isHermitian)
                  isRelFormBounded_xxzChainV_docA.isHermitian Λ) β
                (TauCeti.QuantumSpin.inclusion hY B)‖ ≤
            docC1 1 1 * ‖A‖ * ‖B‖ * Real.exp (docC2 1 1 * ((#X + #Y : ℕ) : ℝ)) *
              Real.exp (-(setDist (X : Set (Lattice 1)) (Y : Set (Lattice 1)) : ℝ) /
                docXi 1 1)) ∧
    (∀ (Λ Λ' : Finset (Lattice 1)) (hΛ' : Λ' ⊆ Λ) (β : ℝ), 0 ≤ β →
      ∀ (Y : Finset (Lattice 1)) (hY : Y ⊆ Λ'), IsRConnected 1 Y →
        ∀ (B : LocalAlg Y 2),
          ‖gibbsExp 1 xxzChainH0 xxzChainV Λ
                (isHermitian_H (fun x ↦ (isGappedOnSite_xxzChainH0 x).isHermitian)
                  isRelFormBounded_xxzChainV_docA.isHermitian Λ) β
                (TauCeti.QuantumSpin.inclusion (hY.trans hΛ') B) -
              gibbsExp 1 xxzChainH0 xxzChainV Λ'
                (isHermitian_H (fun x ↦ (isGappedOnSite_xxzChainH0 x).isHermitian)
                  isRelFormBounded_xxzChainV_docA.isHermitian Λ') β
                (TauCeti.QuantumSpin.inclusion hY B)‖ ≤
            liC1 1 2 1 * ‖B‖ * Real.exp (liC2 1 2 1 * (#Y : ℝ)) *
              Real.exp (-(setDist (Y : Set (Lattice 1))
                ((Λ \ Λ' : Finset (Lattice 1)) : Set (Lattice 1)) : ℝ) / liXi 1 2 1)) ∧
    (∀ (Λ X : Finset (Lattice 1)) (hX : X ⊆ Λ), IsRConnected 1 X →
      ∀ (W : LocalAlg X 2) (hW : W.IsHermitian) (β : ℝ), 0 ≤ β →
      ∀ (Y : Finset (Lattice 1)) (hY : Y ⊆ Λ), IsRConnected 1 Y →
      ∀ (B : LocalAlg Y 2),
        ‖gibbsExp 1 xxzChainH0 xxzChainV Λ
              (isHermitian_H (fun x ↦ (isGappedOnSite_xxzChainH0 x).isHermitian)
                isRelFormBounded_xxzChainV_docA.isHermitian Λ) β
              (TauCeti.QuantumSpin.inclusion hY B) -
            gibbsExp_tilde 1 xxzChainH0 xxzChainV W Λ hX
              ((isHermitian_H (fun x ↦ (isGappedOnSite_xxzChainH0 x).isHermitian)
                isRelFormBounded_xxzChainV_docA.isHermitian Λ).add
                (hW.isSelfAdjoint.map _).isHermitian) β
              (TauCeti.QuantumSpin.inclusion hY B)‖ ≤
          lpplC1 1 2 1 * ‖B‖ * Real.exp (2 * β * ‖W‖) *
            Real.exp (lpplC2 1 2 1 * ((#X + #Y : ℕ) : ℝ)) *
            Real.exp (-(setDist (X : Set (Lattice 1)) (Y : Set (Lattice 1)) : ℝ) /
              lpplXi 1 2 1)) :=
  ⟨fun Λ β hβ X Y hX hY hXconn hYconn A B ↦
      thm_DoC_explicit 1 2 1 Λ xxzChainH0 xxzChainV isGappedOnSite_xxzChainH0
        isRelFormBounded_xxzChainV_docA β hβ X Y hX hY hXconn hYconn A B,
    fun Λ Λ' hΛ' β hβ Y hY hYconn B ↦
      thm_LI_explicit 1 2 1 Λ Λ' hΛ' xxzChainH0 xxzChainV isGappedOnSite_xxzChainH0
        (by rw [liA_def, ← docA_def]; exact isRelFormBounded_xxzChainV_docA) β hβ Y hY hYconn B,
    fun Λ X hX hXconn W hW β hβ Y hY hYconn B ↦
      thm_LPPL_explicit 1 2 1 Λ xxzChainH0 xxzChainV isGappedOnSite_xxzChainH0
        (by rw [lpplA_def, ← docA_def]; exact isRelFormBounded_xxzChainV_docA)
        X hX hXconn W hW β hβ Y hY hYconn B⟩

end XXZConcreteWitness

end Papers.arxiv_2508_15907

end
