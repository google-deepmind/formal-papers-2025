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

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import TauCeti.Analysis.Complex.Sqrt

/-!
# Epsilon Contractions, Local Actions, and Two-Qubit Concurrence

Establishes the $2 \times 2$ $\epsilon$-tensor contraction identities, algebraic properties of
local $\mathrm{LU}/\mathrm{LSL}/\mathrm{LGL}$ actions and qubit permutations, and the two-qubit
concurrence warmup.

## Main declarations

- Epsilon contractions: `epsilon_antisymm`, `sum_epsilon_mul`, `sum_two_epsilon`,
  `epsilon_mul_epsilon_sum`, `epsilon_mul_epsilon_sum_left`, `epsilon_mul_epsilon_eq`,
  `epsilon_traf`
- Actions & equivalences: `localAction_one`, `localAction_mul`, `localAction_smul`,
  `localAction_fun_smul`, `localAction_idx₃`, `norm_det_of_mem_unitaryGroup`,
  `localAction_unitary_norm`, `localAction₂_one`, `localAction₂_mul`, `localAction₂_smul`,
  `localAction₂_unitary_norm`, `lUEquiv_equivalence`, `lSLEquiv_equivalence`,
  `lGLEquiv_equivalence`, `lUEquiv_norm_eq`, `lSLEquiv_implies_lGLEquiv`,
  `lUEquiv_implies_lGLEquiv`, `lGLEquiv_iff_exists_scalar_lSLEquiv`, `permAction_id`,
  `permAction_mul`, `norm_permAction`
- Two-qubit warmup: `twoQubitQuadForm_eq_eps`, `twoQubitQuadForm_eq_inner_spinFlip`,
  `norm_spinFlip₂`, `twoQubitQuadForm_smul`, `twoQubitQuadForm_localAction₂`,
  `twoQubitQuadForm_swap`, `twoQubitConcurrence_nonneg`,
  `twoQubitConcurrence_eq_norm_inner_spinFlip`, `twoQubitConcurrence_sq_eq_det_partialTraceRight`,
  `twoQubitConcurrence_sq_eq_det_partialTraceLeft`,
  `twoQubitConcurrence_sq_eq_linearEntropy_partialTraceRight`,
  `twoQubitConcurrence_sq_eq_linearEntropy_partialTraceLeft`,
  `twoQubitConcurrence_eq_det_partialTraceRight`, `twoQubitConcurrence_eq_det_partialTraceLeft`,
  `twoQubitConcurrence_eq_linearEntropy_partialTraceRight`,
  `twoQubitConcurrence_eq_linearEntropy_partialTraceLeft`,
  `twoQubitConcurrence_pos_iff_not_product`, `twoQubitConcurrence_bellVec`,
  `twoQubitConcurrence_le_norm_sq`, `twoQubitConcurrence_le_one`

## Source correspondence

Corresponds to `3qbW.tex` (`arXiv:2511.07617v3`), Section 2
(`\\label{sec:3qb}`, lines 215--360).

## Formalization notes

None.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix

namespace Papers.arxiv_2511_07617

/-! ### 1. Epsilon Identities -/

/-- Antisymmetry of the $2 \times 2$ Levi-Civita symbol $\epsilon_{ji} = -\epsilon_{ij}$. -/
theorem epsilon_antisymm (i j : Fin 2) : epsilon j i = -epsilon i j := by
  fin_cases i <;> fin_cases j <;> simp

/-- Contraction of a $2 \times 2$ array against $\epsilon$:
$\sum_{i, i'} \epsilon_{i i'} f(i, i') = f(0, 1) - f(1, 0)$. -/
theorem sum_epsilon_mul (f : Fin 2 → Fin 2 → ℂ) :
    (∑ i : Fin 2, ∑ i' : Fin 2, epsilon i i' * f i i') = f 0 1 - f 1 0 := by
  simp [Fin.sum_univ_two]; ring

/-- Explicit expansion of a double $\epsilon$-contraction
$\sum_{a,a',b,b'} \epsilon_{aa'} \epsilon_{bb'} f(a, a', b, b')$. -/
theorem sum_two_epsilon (f : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) :
    (∑ a : Fin 2, ∑ a' : Fin 2, ∑ b : Fin 2, ∑ b' : Fin 2,
      epsilon a a' * (epsilon b b' * f a a' b b')) =
    (f 0 1 0 1 - f 0 1 1 0) - (f 1 0 0 1 - f 1 0 1 0) := by
  simp [Fin.sum_univ_two]; ring

/-- Single-index contraction $\sum_m \epsilon_{im} \epsilon_{lm} = \delta_{il}$. -/
theorem epsilon_mul_epsilon_sum (i l : Fin 2) :
    (∑ m : Fin 2, epsilon i m * epsilon l m) = if i = l then 1 else 0 := by
  fin_cases i <;> fin_cases l <;> simp [Fin.sum_univ_two]

/-- Single-index left contraction $\sum_m \epsilon_{mi} \epsilon_{ml} = \delta_{il}$. -/
theorem epsilon_mul_epsilon_sum_left (i l : Fin 2) :
    (∑ m : Fin 2, epsilon m i * epsilon m l) = if i = l then 1 else 0 := by
  fin_cases i <;> fin_cases l <;> simp [Fin.sum_univ_two]

/-- Kronecker-delta expansion $\epsilon_{ii'} \epsilon_{ll'} = \delta_{il}\delta_{i'l'} -
\delta_{il'}\delta_{i'l}$. -/
theorem epsilon_mul_epsilon_eq (i i' l l' : Fin 2) :
    epsilon i i' * epsilon l l' =
      (if i = l then 1 else 0) * (if i' = l' then 1 else 0) -
        (if i = l' then 1 else 0) * (if i' = l then 1 else 0) := by
  fin_cases i <;> fin_cases i' <;> fin_cases l <;> fin_cases l' <;> simp

/-- Transformation law for $\epsilon$ under a $2 \times 2$ matrix $A$:
$\sum_{i, i'} \epsilon_{ii'} A_{ij} A_{i'j'} = \det(A)\,\epsilon_{jj'}$. -/
theorem epsilon_traf (A : Matrix (Fin 2) (Fin 2) ℂ) (j j' : Fin 2) :
    (∑ i : Fin 2, ∑ i' : Fin 2, epsilon i i' * A i j * A i' j') = A.det * epsilon j j' := by
  fin_cases j <;> fin_cases j' <;> simp [Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

/-! ### 2. Local Actions, Group Equivalences, and Qubit Permutations -/

/-- Expansion of a sum over `Fin 3 → Fin 2` into nested sums over `idx₃ i j k`. -/
theorem sum_fin3_fin2 (f : (Fin 3 → Fin 2) → ℂ) :
    (∑ τ : Fin 3 → Fin 2, f τ) =
      ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, f (idx₃ i j k) := by
  let e : (Fin 2 × Fin 2 × Fin 2) ≃ (Fin 3 → Fin 2) :=
    { toFun := fun p ↦ idx₃ p.1 p.2.1 p.2.2
      invFun := fun τ ↦ (τ 0, τ 1, τ 2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun τ ↦ funext fun a ↦ by fin_cases a <;> rfl }
  rw [← Equiv.sum_comp e f]
  simp only [Fintype.sum_prod_type]
  rfl

/-- Eta expansion of a three-qubit bitstring `σ : Fin 3 → Fin 2` as `idx₃ (σ 0) (σ 1) (σ 2)`. -/
theorem idx₃_eta (σ : Fin 3 → Fin 2) : σ = idx₃ (σ 0) (σ 1) (σ 2) :=
  funext fun a ↦ by fin_cases a <;> rfl

/-- Composition of `idx₃ i j k` with the transposition swapping qubits `0` and `1`. -/
theorem idx₃_comp_swap_zero_one (i j k : Fin 2) :
    idx₃ i j k ∘ Equiv.swap (0 : Fin 3) 1 = idx₃ j i k :=
  funext fun a ↦ by fin_cases a <;> rfl

/-- Composition of `idx₃ i j k` with the transposition swapping qubits `0` and `2`. -/
theorem idx₃_comp_swap_zero_two (i j k : Fin 2) :
    idx₃ i j k ∘ Equiv.swap (0 : Fin 3) 2 = idx₃ k j i :=
  funext fun a ↦ by fin_cases a <;> rfl

/-- Composition of `idx₃ i j k` with the transposition swapping qubits `1` and `2`. -/
theorem idx₃_comp_swap_one_two (i j k : Fin 2) :
    idx₃ i j k ∘ Equiv.swap (1 : Fin 3) 2 = idx₃ i k j :=
  funext fun a ↦ by fin_cases a <;> rfl

/-- The identity triple acts trivially under `localAction`. -/
@[simp]
theorem localAction_one (ψ : ThreeQubitVec) : localAction (fun _ ↦ 1) ψ = ψ := by
  refine PiLp.ext fun σ ↦ ?_
  rw [localAction_apply]
  have h1 : ∀ τ : Fin 3 → Fin 2,
      (∏ a : Fin 3, (1 : Matrix (Fin 2) (Fin 2) ℂ) (σ a) (τ a)) * ψ.ofLp τ =
        if τ = σ then ψ.ofLp σ else 0 := fun τ ↦ by
    by_cases h : τ = σ
    · subst h; simp
    · obtain ⟨a, ha⟩ := Function.ne_iff.mp h
      have hp : (∏ b : Fin 3, (1 : Matrix (Fin 2) (Fin 2) ℂ) (σ b) (τ b)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ a) (by simp [Ne.symm ha])
      simp [h, hp]
  simp [h1]

/-- Multiplicativity of `localAction` under componentwise matrix multiplication. -/
theorem localAction_mul (A B : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (ψ : ThreeQubitVec) :
    localAction (fun a ↦ A a * B a) ψ = localAction A (localAction B ψ) := by
  rw [localAction_def, localAction_def, localAction_def, ← Matrix.piIsometry_mul,
    Matrix.mulVec_mulVec]

/-- Linearity of `localAction` under scalar multiplication on state vectors. -/
theorem localAction_smul (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) (ψ : ThreeQubitVec) :
    localAction A (c • ψ) = c • localAction A ψ := by
  rw [localAction_def, localAction_def, WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul]

/-- Multilinearity of `localAction` under per-qubit scalar rescaling. -/
theorem localAction_fun_smul (c : Fin 3 → ℂ) (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (ψ : ThreeQubitVec) :
    localAction (fun a ↦ c a • A a) ψ = (∏ a, c a) • localAction A ψ := by
  refine PiLp.ext fun σ ↦ ?_
  simp only [localAction_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    WithLp.ofLp_smul, Pi.smul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_; ring

/-- Computational-basis expansion of `localAction A ψ` on `idx₃ i j k`. -/
theorem localAction_idx₃ (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (ψ : ThreeQubitVec)
    (i j k : Fin 2) :
    (localAction A ψ).ofLp (idx₃ i j k) =
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
        A 0 i a * A 1 j b * A 2 k c * ψ.ofLp (idx₃ a b c) := by
  rw [localAction_apply, sum_fin3_fin2]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ ?_
  simp [Fin.prod_univ_three, mul_assoc]

/-- Action of a single-qubit operator on qubit `0` in the `idx₃` basis. -/
theorem localAction_singleLocalOp_zero (M : Matrix (Fin 2) (Fin 2) ℂ) (ψ : ThreeQubitVec)
    (i j k : Fin 2) :
    (localAction (singleLocalOp 0 M) ψ).ofLp (idx₃ i j k) =
      ∑ a : Fin 2, M i a * ψ.ofLp (idx₃ a j k) := by
  rw [localAction_idx₃]
  simp [Fin.sum_univ_two, Matrix.one_apply]

/-- Action of a single-qubit operator on qubit `1` in the `idx₃` basis. -/
theorem localAction_singleLocalOp_one (M : Matrix (Fin 2) (Fin 2) ℂ) (ψ : ThreeQubitVec)
    (i j k : Fin 2) :
    (localAction (singleLocalOp 1 M) ψ).ofLp (idx₃ i j k) =
      ∑ b : Fin 2, M j b * ψ.ofLp (idx₃ i b k) := by
  rw [localAction_idx₃]
  simp [Fin.sum_univ_two, Matrix.one_apply]

/-- Action of a single-qubit operator on qubit `2` in the `idx₃` basis. -/
theorem localAction_singleLocalOp_two (M : Matrix (Fin 2) (Fin 2) ℂ) (ψ : ThreeQubitVec)
    (i j k : Fin 2) :
    (localAction (singleLocalOp 2 M) ψ).ofLp (idx₃ i j k) =
      ∑ c : Fin 2, M k c * ψ.ofLp (idx₃ i j c) := by
  rw [localAction_idx₃]
  simp [Fin.sum_univ_two, Matrix.one_apply]

/-- Every $2 \times 2$ unitary matrix has determinant of unit modulus. -/
theorem norm_det_of_mem_unitaryGroup (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖(U : Matrix (Fin 2) (Fin 2) ℂ).det‖ = 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := U
  have hU : Mᴴ * M = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  have hdet : star M.det * M.det = 1 := by
    rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, hU, Matrix.det_one]
  have hsq : ‖M.det‖ ^ 2 = 1 := by
    have hre := congrArg RCLike.re hdet
    rw [mul_comm, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re,
      RCLike.one_re] at hre
    exact hre
  nlinarith [norm_nonneg M.det]

private lemma norm_sq_mulVec_of_conjTranspose_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : Mᴴ * M = 1) (v : EuclideanSpace ℂ n) :
    ‖WithLp.toLp 2 (M *ᵥ v.ofLp)‖ ^ 2 = ‖v‖ ^ 2 := by
  have hinner : ⟪WithLp.toLp 2 (M *ᵥ v.ofLp), WithLp.toLp 2 (M *ᵥ v.ofLp)⟫_ℂ = ⟪v, v⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      WithLp.ofLp_toLp, dotProduct_comm (M *ᵥ v.ofLp), Matrix.star_mulVec,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hM, Matrix.one_mulVec, dotProduct_comm]
  have hre := congrArg (RCLike.re (K := ℂ)) hinner
  simpa only [inner_self_eq_norm_sq] using hre

/-- Local unitary operations preserve the Euclidean norm of three-qubit vectors. -/
theorem localAction_unitary_norm (U : Fin 3 → Matrix.unitaryGroup (Fin 2) ℂ)
    (ψ : ThreeQubitVec) :
    ‖localAction (fun a ↦ (U a : Matrix (Fin 2) (Fin 2) ℂ)) ψ‖ = ‖ψ‖ := by
  let W : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun a ↦ U a
  have hiso : (Matrix.piIsometry W)ᴴ * Matrix.piIsometry W = 1 :=
    Matrix.conjTranspose_mul_piIsometry_of_isometry W fun a ↦ by
      simpa only [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self (U a)
  have hnormSq : ‖localAction W ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [localAction_def]; exact norm_sq_mulVec_of_conjTranspose_mul_eq_one hiso ψ
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnormSq

/-- The identity pair acts trivially under `localAction₂`. -/
@[simp]
theorem localAction₂_one (φ : TwoQubitVec) : localAction₂ 1 1 φ = φ := by
  rw [localAction₂_def, Matrix.one_kronecker_one, Matrix.one_mulVec]

/-- Multiplicativity of `localAction₂` under matrix multiplication on each qubit. -/
theorem localAction₂_mul (A₁ B₁ A₂ B₂ : Matrix (Fin 2) (Fin 2) ℂ) (φ : TwoQubitVec) :
    localAction₂ (A₁ * B₁) (A₂ * B₂) φ = localAction₂ A₁ A₂ (localAction₂ B₁ B₂ φ) := by
  rw [localAction₂_def, localAction₂_def, localAction₂_def, Matrix.mul_kronecker_mul,
    Matrix.mulVec_mulVec]

/-- Linearity of `localAction₂` under scalar multiplication. -/
theorem localAction₂_smul (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) (φ : TwoQubitVec) :
    localAction₂ A₁ A₂ (c • φ) = c • localAction₂ A₁ A₂ φ := by
  rw [localAction₂_def, localAction₂_def, WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul]

/-- Local unitary operations preserve the Euclidean norm of two-qubit vectors. -/
theorem localAction₂_unitary_norm (U₁ U₂ : Matrix.unitaryGroup (Fin 2) ℂ) (φ : TwoQubitVec) :
    ‖localAction₂ (U₁ : Matrix (Fin 2) (Fin 2) ℂ) (U₂ : Matrix (Fin 2) (Fin 2) ℂ) φ‖ = ‖φ‖ := by
  have hU₁ : (U₁ : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (U₁ : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U₁
  have hU₂ : (U₂ : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (U₂ : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U₂
  have hiso : ((U₁ : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (U₂ : Matrix (Fin 2) (Fin 2) ℂ))ᴴ *
      ((U₁ : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (U₂ : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU₁, hU₂,
      Matrix.one_kronecker_one]
  have hnormSq : ‖localAction₂ (U₁ : Matrix (Fin 2) (Fin 2) ℂ)
      (U₂ : Matrix (Fin 2) (Fin 2) ℂ) φ‖ ^ 2 = ‖φ‖ ^ 2 := by
    rw [localAction₂_def]; exact norm_sq_mulVec_of_conjTranspose_mul_eq_one hiso φ
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnormSq

/-- Local unitary equivalence `LUEquiv` is an equivalence relation. -/
theorem lUEquiv_equivalence : Equivalence LUEquiv where
  refl ψ := (lUEquiv_iff ψ ψ).mpr ⟨fun _ ↦ 1, by simp⟩
  symm {ψ φ} h := by
    obtain ⟨U, rfl⟩ := (lUEquiv_iff ψ φ).mp h
    refine (lUEquiv_iff φ _).mpr ⟨fun a ↦ (U a)⁻¹, ?_⟩
    rw [← localAction_mul]
    have hinv : (fun a : Fin 3 ↦ (((U a)⁻¹ : Matrix.unitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) * U a) = fun _ ↦ 1 :=
      funext fun a ↦ by rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one]
    rw [hinv, localAction_one]
  trans {ψ φ χ} h₁ h₂ := by
    obtain ⟨U, rfl⟩ := (lUEquiv_iff ψ φ).mp h₁
    obtain ⟨V, rfl⟩ := (lUEquiv_iff φ χ).mp h₂
    exact (lUEquiv_iff _ χ).mpr ⟨fun a ↦ U a * V a, (localAction_mul _ _ χ).symm⟩

/-- Local special linear equivalence `LSLEquiv` is an equivalence relation. -/
theorem lSLEquiv_equivalence : Equivalence LSLEquiv where
  refl ψ := (lSLEquiv_iff ψ ψ).mpr ⟨fun _ ↦ 1, by simp⟩
  symm {ψ φ} h := by
    obtain ⟨A, rfl⟩ := (lSLEquiv_iff ψ φ).mp h
    refine (lSLEquiv_iff φ _).mpr ⟨fun a ↦ (A a)⁻¹, ?_⟩
    rw [← localAction_mul]
    have hinv : (fun a : Fin 3 ↦ (((A a)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) * A a) = fun _ ↦ 1 :=
      funext fun a ↦ by
        rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one]
    rw [hinv, localAction_one]
  trans {ψ φ χ} h₁ h₂ := by
    obtain ⟨A, rfl⟩ := (lSLEquiv_iff ψ φ).mp h₁
    obtain ⟨B, rfl⟩ := (lSLEquiv_iff φ χ).mp h₂
    exact (lSLEquiv_iff _ χ).mpr ⟨fun a ↦ A a * B a, (localAction_mul _ _ χ).symm⟩

/-- Local general linear (SLOCC) equivalence `LGLEquiv` is an equivalence relation. -/
theorem lGLEquiv_equivalence : Equivalence LGLEquiv where
  refl ψ := (lGLEquiv_iff ψ ψ).mpr ⟨fun _ ↦ 1, by simp⟩
  symm {ψ φ} h := by
    obtain ⟨A, rfl⟩ := (lGLEquiv_iff ψ φ).mp h
    refine (lGLEquiv_iff φ _).mpr ⟨fun a ↦ (A a)⁻¹, ?_⟩
    rw [← localAction_mul]
    have hinv : (fun a : Fin 3 ↦ (((A a)⁻¹ : GL (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) * A a) = fun _ ↦ 1 :=
      funext fun a ↦ (A a).inv_mul
    rw [hinv, localAction_one]
  trans {ψ φ χ} h₁ h₂ := by
    obtain ⟨A, rfl⟩ := (lGLEquiv_iff ψ φ).mp h₁
    obtain ⟨B, rfl⟩ := (lGLEquiv_iff φ χ).mp h₂
    exact (lGLEquiv_iff _ χ).mpr ⟨fun a ↦ A a * B a, (localAction_mul _ _ χ).symm⟩

/-- `LUEquiv` vectors have equal Euclidean norm. -/
theorem lUEquiv_norm_eq {ψ φ : ThreeQubitVec} (h : LUEquiv ψ φ) : ‖ψ‖ = ‖φ‖ := by
  obtain ⟨U, rfl⟩ := (lUEquiv_iff ψ φ).mp h
  exact localAction_unitary_norm U φ

/-- `LSLEquiv` implies `LGLEquiv`. -/
theorem lSLEquiv_implies_lGLEquiv {ψ φ : ThreeQubitVec} (h : LSLEquiv ψ φ) : LGLEquiv ψ φ := by
  obtain ⟨A, rfl⟩ := (lSLEquiv_iff ψ φ).mp h
  exact (lGLEquiv_iff _ φ).mpr ⟨fun a ↦ Matrix.SpecialLinearGroup.toGL (A a), rfl⟩

/-- `LUEquiv` implies `LGLEquiv`. -/
theorem lUEquiv_implies_lGLEquiv {ψ φ : ThreeQubitVec} (h : LUEquiv ψ φ) : LGLEquiv ψ φ := by
  obtain ⟨U, rfl⟩ := (lUEquiv_iff ψ φ).mp h
  exact (lGLEquiv_iff _ φ).mpr ⟨fun a ↦ ⟨↑(U a), ↑(star (U a)),
    Unitary.coe_mul_star_self (U a), Unitary.coe_star_mul_self (U a)⟩, rfl⟩

/-- `LGLEquiv` coincides with `LSLEquiv` up to a nonzero scalar factor. -/
theorem lGLEquiv_iff_exists_scalar_lSLEquiv (ψ φ : ThreeQubitVec) :
    LGLEquiv ψ φ ↔ ∃ c : ℂ, c ≠ 0 ∧ LSLEquiv ψ (c • φ) := by
  constructor
  · intro h
    obtain ⟨G, rfl⟩ := (lGLEquiv_iff ψ φ).mp h
    let r : Fin 3 → ℂ := fun a ↦ Complex.sqrt (G a : Matrix (Fin 2) (Fin 2) ℂ).det
    have hr_sq (a : Fin 3) : r a ^ 2 = (G a : Matrix (Fin 2) (Fin 2) ℂ).det := Complex.sq_sqrt _
    have hr_ne (a : Fin 3) : r a ≠ 0 := fun h0 ↦
      (Matrix.GeneralLinearGroup.det (G a)).ne_zero <| by
        change (G a : Matrix (Fin 2) (Fin 2) ℂ).det = 0
        rw [← hr_sq a, h0]; norm_num
    let A : Fin 3 → Matrix.SpecialLinearGroup (Fin 2) ℂ := fun a ↦
      ⟨(r a)⁻¹ • (G a : Matrix (Fin 2) (Fin 2) ℂ), by
        rw [Matrix.det_smul, Fintype.card_fin, inv_pow, hr_sq a, inv_mul_cancel₀]
        rw [← hr_sq a]; exact pow_ne_zero 2 (hr_ne a)⟩
    refine ⟨∏ a, r a, Finset.prod_ne_zero_iff.mpr fun a _ ↦ hr_ne a,
      (lSLEquiv_iff _ _).mpr ⟨A, ?_⟩⟩
    have hsmul : (fun a ↦ (G a : Matrix (Fin 2) (Fin 2) ℂ)) =
        fun a ↦ r a • (A a : Matrix (Fin 2) (Fin 2) ℂ) :=
      funext fun a ↦ by simp [A, smul_smul, mul_inv_cancel₀ (hr_ne a)]
    rw [hsmul, localAction_fun_smul, localAction_smul]
  · rintro ⟨c, hc, h⟩
    obtain ⟨A, rfl⟩ := (lSLEquiv_iff ψ (c • φ)).mp h
    let B0 : GL (Fin 2) ℂ :=
      ⟨c • (A 0 : Matrix (Fin 2) (Fin 2) ℂ), c⁻¹ • ((A 0)⁻¹ : Matrix (Fin 2) (Fin 2) ℂ),
        by simp [smul_smul, hc], by simp [smul_smul, hc]⟩
    let B : Fin 3 → GL (Fin 2) ℂ := fun a ↦
      if a = 0 then B0 else Matrix.SpecialLinearGroup.toGL (A a)
    refine (lGLEquiv_iff _ φ).mpr ⟨B, ?_⟩
    have hB : (fun a ↦ (B a : Matrix (Fin 2) (Fin 2) ℂ)) =
        fun a ↦ (if a = 0 then c else 1) • (A a : Matrix (Fin 2) (Fin 2) ℂ) :=
      funext fun a ↦ by fin_cases a <;> simp [B, B0]
    rw [hB, localAction_fun_smul, localAction_smul]; simp

/-- The identity permutation acts trivially under `permAction`. -/
@[simp]
theorem permAction_id (ψ : ThreeQubitVec) : permAction 1 ψ = ψ :=
  PiLp.ext fun σ ↦ by rw [permAction_apply]; rfl

/-- Composition law for qubit permutations under `permAction`. -/
theorem permAction_mul (π₁ π₂ : Equiv.Perm (Fin 3)) (ψ : ThreeQubitVec) :
    permAction (π₁ * π₂) ψ = permAction π₁ (permAction π₂ ψ) :=
  PiLp.ext fun σ ↦ by simp only [permAction_apply]; rfl

/-- Qubit permutations preserve the Euclidean norm of three-qubit vectors. -/
theorem norm_permAction (π : Equiv.Perm (Fin 3)) (ψ : ThreeQubitVec) :
    ‖permAction π ψ‖ = ‖ψ‖ := by
  have hsq : ‖permAction π ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, permAction_apply]
    let e : (Fin 3 → Fin 2) ≃ (Fin 3 → Fin 2) :=
      { toFun := fun σ ↦ σ ∘ π, invFun := fun σ ↦ σ ∘ π.symm
        left_inv := fun σ ↦ funext fun i ↦ by simp
        right_inv := fun σ ↦ funext fun i ↦ by simp }
    simpa [e] using Equiv.sum_comp e (fun σ ↦ ‖ψ.ofLp σ‖ ^ 2)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-! ### 3. Two-Qubit Warmup -/

/-- $\epsilon$-contraction formula for the two-qubit quadratic form
$q(\phi) = \sum \epsilon_{ii'} \epsilon_{jj'} \phi^{ij} \phi^{i'j'}$. -/
theorem twoQubitQuadForm_eq_eps (φ : TwoQubitVec) :
    twoQubitQuadForm φ =
      ∑ i : Fin 2, ∑ i' : Fin 2, ∑ j : Fin 2, ∑ j' : Fin 2,
        epsilon i i' * epsilon j j' * φ.ofLp (i, j) * φ.ofLp (i', j') := by
  rw [twoQubitQuadForm_def, Matrix.det_fin_two]
  simp only [Matrix.unflattenBipartite_apply, Fin.sum_univ_two, epsilon_zero_zero,
    epsilon_zero_one, epsilon_one_zero, epsilon_one_one]
  ring

/-- Inner-product representation $q(\phi) = \langle \tilde{\phi} | \phi \rangle$. -/
theorem twoQubitQuadForm_eq_inner_spinFlip (φ : TwoQubitVec) :
    twoQubitQuadForm φ = ⟪spinFlip₂ φ, φ⟫_ℂ := by
  change -QuantumInformation.twoQubitSpinFlipAmplitude φ =
    ⟪-QuantumInformation.twoQubitSpinFlip φ, φ⟫_ℂ
  rw [inner_neg_left, QuantumInformation.inner_twoQubitSpinFlip_left]

/-- The two-qubit spin-flip operation is norm-preserving. -/
theorem norm_spinFlip₂ (φ : TwoQubitVec) : ‖spinFlip₂ φ‖ = ‖φ‖ := by
  change ‖-QuantumInformation.twoQubitSpinFlip φ‖ = ‖φ‖
  rw [norm_neg, QuantumInformation.twoQubitSpinFlip.norm_map]

/-- Scalar homogeneity of `twoQubitQuadForm`. -/
theorem twoQubitQuadForm_smul (c : ℂ) (φ : TwoQubitVec) :
    twoQubitQuadForm (c • φ) = c ^ 2 * twoQubitQuadForm φ := by
  rw [twoQubitQuadForm_def, twoQubitQuadForm_def, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.unflattenBipartite_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma unflattenBipartite_localAction₂ (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℂ)
    (φ : TwoQubitVec) :
    Matrix.unflattenBipartite (localAction₂ A₁ A₂ φ).ofLp =
      A₁ * Matrix.unflattenBipartite φ.ofLp * A₂ᵀ := by
  ext i j
  simp only [Matrix.unflattenBipartite_apply, localAction₂_apply, Fintype.sum_prod_type,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_; ring

/-- Local transformation law $q((A_1 \otimes A_2)|\phi\rangle) = \det(A_1)\det(A_2)\,q(\phi)$. -/
theorem twoQubitQuadForm_localAction₂ (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℂ) (φ : TwoQubitVec) :
    twoQubitQuadForm (localAction₂ A₁ A₂ φ) = A₁.det * A₂.det * twoQubitQuadForm φ := by
  rw [twoQubitQuadForm_def, unflattenBipartite_localAction₂, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, twoQubitQuadForm_def]
  ring

/-- Swap invariance of `twoQubitQuadForm` under exchanging the two qubits. -/
theorem twoQubitQuadForm_swap (φ : TwoQubitVec) :
    twoQubitQuadForm (WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦ φ.ofLp (p.2, p.1)) =
      twoQubitQuadForm φ := by
  rw [twoQubitQuadForm_def, twoQubitQuadForm_def]
  have hT : Matrix.unflattenBipartite
      (WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦ φ.ofLp (p.2, p.1)).ofLp =
      (Matrix.unflattenBipartite φ.ofLp)ᵀ := by ext i j; simp
  rw [hT, Matrix.det_transpose]

/-- Nonnegativity of two-qubit concurrence. -/
theorem twoQubitConcurrence_nonneg (φ : TwoQubitVec) : 0 ≤ twoQubitConcurrence φ :=
  QuantumInformation.twoQubitConcurrence_nonneg φ

/-- Overlap magnitude expression $c_{1|2}(\phi) = |\langle \tilde{\phi} | \phi \rangle|$. -/
theorem twoQubitConcurrence_eq_norm_inner_spinFlip (φ : TwoQubitVec) :
    twoQubitConcurrence φ = ‖⟪spinFlip₂ φ, φ⟫_ℂ‖ := by
  rw [twoQubitConcurrence_def, twoQubitQuadForm_eq_inner_spinFlip]

private lemma fin_two_four_det_eq {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) :
    4 * RCLike.re M.det = 2 * (RCLike.re M.trace ^ 2 - RCLike.re (M ^ 2).trace) := by
  have hconj : (starRingEnd ℂ) M.trace = M.trace := by
    rw [← RCLike.star_def, ← Matrix.trace_conjTranspose, hM.eq]
  have htr_re : ((RCLike.re M.trace : ℝ) : ℂ) = M.trace :=
    (RCLike.conj_eq_iff_re (K := ℂ)).mp hconj
  have hre_sq : RCLike.re (M.trace ^ 2) = RCLike.re M.trace ^ 2 := by
    conv_lhs => rw [← htr_re, ← Complex.ofReal_pow]
    exact Complex.ofReal_re _
  have halg : 4 * M.det = 2 * (M.trace ^ 2 - (M ^ 2).trace) := by
    simp only [sq, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hre := congrArg RCLike.re halg
  simp only [RCLike.re_to_complex, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero, Complex.sub_re] at hre
  simpa only [← RCLike.re_to_complex, hre_sq] using hre

/-- Squared two-qubit concurrence via the determinant of the right partial trace. -/
theorem twoQubitConcurrence_sq_eq_det_partialTraceRight (φ : TwoQubitVec) :
    twoQubitConcurrence φ ^ 2 =
      4 * RCLike.re (Matrix.pureStateDensity φ).partialTraceRight.det :=
  QuantumInformation.twoQubitConcurrence_sq_eq_four_mul_det_partialTraceRight φ

/-- Squared two-qubit concurrence via the determinant of the left partial trace. -/
theorem twoQubitConcurrence_sq_eq_det_partialTraceLeft (φ : TwoQubitVec) :
    twoQubitConcurrence φ ^ 2 =
      4 * RCLike.re (Matrix.pureStateDensity φ).partialTraceLeft.det := by
  let A := Matrix.unflattenBipartite φ.ofLp
  have hdet : RCLike.re (Aᴴ * A)ᵀ.det = ‖A.det‖ ^ 2 := by
    simp [Matrix.det_transpose, Matrix.det_mul, Matrix.det_conjTranspose, RCLike.star_def,
      RCLike.mul_conj, ← Complex.ofReal_pow]
  rw [twoQubitConcurrence_def, twoQubitQuadForm_def, norm_mul, Complex.norm_ofNat, mul_pow,
    Matrix.pureStateDensity_def, Matrix.partialTraceLeft_pureVecDensity, hdet]
  ring

/-- Squared two-qubit concurrence equals the normalized linear entropy of the right reduced state.
-/
theorem twoQubitConcurrence_sq_eq_linearEntropy_partialTraceRight (φ : TwoQubitVec) :
    twoQubitConcurrence φ ^ 2 =
      2 * (RCLike.re (Matrix.pureStateDensity φ).partialTraceRight.trace ^ 2 -
        RCLike.re ((Matrix.pureStateDensity φ).partialTraceRight ^ 2).trace) := by
  rw [twoQubitConcurrence_sq_eq_det_partialTraceRight]
  exact fin_two_four_det_eq (Matrix.pureStateDensity_posSemidef φ).partialTraceRight.isHermitian

/-- Squared two-qubit concurrence equals the normalized linear entropy of the left reduced
state. -/
theorem twoQubitConcurrence_sq_eq_linearEntropy_partialTraceLeft (φ : TwoQubitVec) :
    twoQubitConcurrence φ ^ 2 =
      2 * (RCLike.re (Matrix.pureStateDensity φ).partialTraceLeft.trace ^ 2 -
        RCLike.re ((Matrix.pureStateDensity φ).partialTraceLeft ^ 2).trace) := by
  rw [twoQubitConcurrence_sq_eq_det_partialTraceLeft]
  exact fin_two_four_det_eq (Matrix.pureStateDensity_posSemidef φ).partialTraceLeft.isHermitian

/-- Reduced-determinant formula $c_{1|2}(\phi) = 2\sqrt{\det(\omega_1)}$. -/
theorem twoQubitConcurrence_eq_det_partialTraceRight (φ : TwoQubitVec) :
    twoQubitConcurrence φ =
      2 * Real.sqrt (RCLike.re (Matrix.pureStateDensity φ).partialTraceRight.det) := by
  rw [← Real.sqrt_sq (twoQubitConcurrence_nonneg φ),
    twoQubitConcurrence_sq_eq_det_partialTraceRight, show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

/-- Reduced-determinant formula $c_{1|2}(\phi) = 2\sqrt{\det(\omega_2)}$. -/
theorem twoQubitConcurrence_eq_det_partialTraceLeft (φ : TwoQubitVec) :
    twoQubitConcurrence φ =
      2 * Real.sqrt (RCLike.re (Matrix.pureStateDensity φ).partialTraceLeft.det) := by
  rw [← Real.sqrt_sq (twoQubitConcurrence_nonneg φ),
    twoQubitConcurrence_sq_eq_det_partialTraceLeft, show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

/-- Linear-entropy formula $c_{1|2}(\phi) = \sqrt{2(\mathrm{tr}(\omega_1)^2 -
\mathrm{tr}(\omega_1^2))}$. -/
theorem twoQubitConcurrence_eq_linearEntropy_partialTraceRight (φ : TwoQubitVec) :
    twoQubitConcurrence φ =
      Real.sqrt (2 * (RCLike.re (Matrix.pureStateDensity φ).partialTraceRight.trace ^ 2 -
        RCLike.re ((Matrix.pureStateDensity φ).partialTraceRight ^ 2).trace)) := by
  rw [← twoQubitConcurrence_sq_eq_linearEntropy_partialTraceRight,
    Real.sqrt_sq (twoQubitConcurrence_nonneg φ)]

/-- Linear-entropy formula $c_{1|2}(\phi) = \sqrt{2(\mathrm{tr}(\omega_2)^2 -
\mathrm{tr}(\omega_2^2))}$. -/
theorem twoQubitConcurrence_eq_linearEntropy_partialTraceLeft (φ : TwoQubitVec) :
    twoQubitConcurrence φ =
      Real.sqrt (2 * (RCLike.re (Matrix.pureStateDensity φ).partialTraceLeft.trace ^ 2 -
        RCLike.re ((Matrix.pureStateDensity φ).partialTraceLeft ^ 2).trace)) := by
  rw [← twoQubitConcurrence_sq_eq_linearEntropy_partialTraceLeft,
    Real.sqrt_sq (twoQubitConcurrence_nonneg φ)]

/-- Two-qubit concurrence is strictly positive if and only if $|\phi\rangle$ is not a product
vector. -/
theorem twoQubitConcurrence_pos_iff_not_product (φ : TwoQubitVec) :
    0 < twoQubitConcurrence φ ↔
      ¬ ∃ u v : EuclideanSpace ℂ (Fin 2), ∀ i j, φ.ofLp (i, j) = u.ofLp i * v.ofLp j := by
  have hpos : 0 < twoQubitConcurrence φ ↔ twoQubitConcurrence φ ≠ 0 :=
    ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (twoQubitConcurrence_nonneg φ) h.symm⟩
  rw [hpos, not_iff_not]
  change QuantumInformation.twoQubitConcurrence φ = 0 ↔ _
  rw [QuantumInformation.twoQubitConcurrence_eq_zero_iff_exists_tensor]
  constructor
  · rintro ⟨u, v, rfl⟩; exact ⟨u, v, fun _ _ ↦ rfl⟩
  · rintro ⟨u, v, huv⟩; exact ⟨u, v, PiLp.ext fun ⟨i, j⟩ ↦ huv i j⟩

/-- The canonical Bell state has concurrence $1$. -/
theorem twoQubitConcurrence_bellVec : twoQubitConcurrence bellVec = 1 := by
  rw [bellVec_def]; exact QuantumInformation.twoQubitConcurrence_bellState

/-- General upper bound $c_{1|2}(\phi) \le \|\phi\|^2$. -/
theorem twoQubitConcurrence_le_norm_sq (φ : TwoQubitVec) :
    twoQubitConcurrence φ ≤ ‖φ‖ ^ 2 := by
  rw [twoQubitConcurrence_eq_norm_inner_spinFlip]
  calc ‖⟪spinFlip₂ φ, φ⟫_ℂ‖
      ≤ ‖spinFlip₂ φ‖ * ‖φ‖ := norm_inner_le_norm _ _
    _ = ‖φ‖ ^ 2 := by rw [norm_spinFlip₂, sq]

/-- Every normalized two-qubit state satisfies $c_{1|2}(\phi) \le 1$. -/
theorem twoQubitConcurrence_le_one {φ : TwoQubitVec}
    (hφ : QuantumInformation.IsNormalizedState φ) :
    twoQubitConcurrence φ ≤ 1 :=
  QuantumInformation.twoQubitConcurrence_le_one ((QuantumInformation.isNormalizedState_iff φ).mp hφ)

end Papers.arxiv_2511_07617

end

end
