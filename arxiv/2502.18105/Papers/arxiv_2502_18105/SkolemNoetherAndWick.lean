module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaston Nieuviarts, "Emergence of Lorentz
   symmetry from an almost-commutative twisted spectral triple", arXiv:2502.18105 (v3),
   https://arxiv.org/abs/2502.18105. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18105.StructuralAutomorphisms

import Mathlib.Algebra.Central.Matrix
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.Algebra.CentralSimple.SkolemNoether
import TauCeti.LinearAlgebra.CliffordAlgebra.CentralSimple.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension

/-!
# Skolem–Noether Unitary Implementers, Phase Relations, and Wick Rotation

Formalization of the second half of Section 3.2 of Gaston Nieuviarts, *Emergence of Lorentz
symmetry from an almost-commutative twisted spectral triple* (`arXiv:2502.18105v3`), under
standard Lean axioms:

1. Skolem–Noether unitary inner implementation `exists_unitary_conj_of_starAlgEquiv` for
   `⋆`-automorphisms of `Matrix N N ℂ`, yielding unitary implementers `K, Γ, C` of `ρ, χ, κ`.
2. Antiunitary charge-conjugation operator `J := C ∘ cc` (`realOpOfMatrix`), anticommutation
   `J v = -v J` (`realOpOfMatrix_anticomm_realVec`), and phase relations for `K, Γ, C`.
3. Riemannian triviality `ρ = id` (`cliffordTwistAlg_eq_refl_of_all_pos`), Wick rotation
   `wickCliffordIso`, Wick charge conjugation `cliffordWickChargeAlg`, factorization
   `κ = κ̂ ∘ ρ = ρ ∘ κ̂` (`propRealPseudo`), `C = K Ĉ` and `J = K ∘ Ĵ`
   (`wickCharge_implementer_eq`), and `K J = (ε₂ * ε') J K`
   (`twist_comm_realOpOfMatrix_up_to_phase`).

## Main declarations

* `Papers.arxiv_2502_18105.exists_unitary_conj_of_starAlgEquiv`,
  `Papers.arxiv_2502_18105.exists_unitary_twist_implementer`,
  `Papers.arxiv_2502_18105.exists_unitary_grading_implementer`,
  `Papers.arxiv_2502_18105.exists_unitary_charge_implementer`
* `Papers.arxiv_2502_18105.realOpOfMatrix`, `Papers.arxiv_2502_18105.twist_matrix_conj_phase`,
  `Papers.arxiv_2502_18105.unitary_commute_phase_of_conj_comm`,
  `Papers.arxiv_2502_18105.structural_implementers_commute_up_to_phase`
* `Papers.arxiv_2502_18105.cliffordTwistAlg_eq_refl_of_all_pos`,
  `Papers.arxiv_2502_18105.wickVec`, `Papers.arxiv_2502_18105.euclidQuadForm`,
  `Papers.arxiv_2502_18105.wickCliffordIso`, `Papers.arxiv_2502_18105.cliffordWickChargeAlg`,
  `Papers.arxiv_2502_18105.propRealPseudo`, `Papers.arxiv_2502_18105.wickCharge_implementer_eq`

## Source correspondence

* `Emergence_of_Lorentz_symmetry_from_an_almost-commutative_twisted_spectral_triple.tex`
  (`arXiv:2502.18105v3`), §3.2 (`L1067–1194`).

## Formalization Notes

None for this module.
-/

public section

noncomputable section

open Complex
open scoped InnerProductSpace ComplexStarModule TensorProduct

namespace Papers.arxiv_2502_18105

/-! ### 1. Skolem–Noether Unitary Implementers and Phase Relations (`L1067–1131`) -/

section SkolemNoetherImplementers

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem conjTranspose_mul_self_of_mem_unitaryGroup {N : Type*} [Fintype N] [DecidableEq N]
    {U : Matrix N N ℂ} (hU : U ∈ Matrix.unitaryGroup N ℂ) : Matrix.conjTranspose U * U = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU

private theorem mul_conjTranspose_self_of_mem_unitaryGroup {N : Type*} [Fintype N] [DecidableEq N]
    {U : Matrix N N ℂ} (hU : U ∈ Matrix.unitaryGroup N ℂ) : U * Matrix.conjTranspose U = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU

private theorem conjTranspose_mem_unitaryGroup {N : Type*} [Fintype N] [DecidableEq N]
    {U : Matrix N N ℂ} (hU : U ∈ Matrix.unitaryGroup N ℂ) :
    Matrix.conjTranspose U ∈ Matrix.unitaryGroup N ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff.mp hU

private theorem exists_exp_angle_of_smul_one_mem_unitaryGroup {N : Type*} [Fintype N]
    [DecidableEq N] [Nonempty N] {U : Matrix N N ℂ} (hU : U ∈ Matrix.unitaryGroup N ℂ)
    {α : ℂ} (hα : U = α • 1) : ∃ θ : ℝ, α = Complex.exp ((θ : ℂ) * Complex.I) := by
  obtain ⟨i₀⟩ := ‹Nonempty N›
  have h1 := conjTranspose_mul_self_of_mem_unitaryGroup hU
  rw [hα, Matrix.conjTranspose_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    Matrix.conjTranspose_one, Matrix.mul_one, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self] at h1
  have h00 := congrArg (fun M : Matrix N N ℂ ↦ M i₀ i₀) h1
  simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one,
    Complex.ofReal_eq_one, Complex.normSq_eq_norm_sq, sq_eq_one_iff] at h00
  have hnorm : ‖α‖ = 1 := h00.resolve_right fun h ↦ by linarith [norm_nonneg α]
  have hexp := Complex.norm_mul_exp_arg_mul_I α
  rw [hnorm, Complex.ofReal_one, one_mul] at hexp
  exact ⟨Complex.arg α, hexp.symm⟩

/-- Every `ℂ`-algebra automorphism of `Matrix N N ℂ` (`[Nonempty N]`) commuting with conjugate
transposition is inner conjugation by a unitary matrix `U ∈ Matrix.unitaryGroup N ℂ`. -/
theorem exists_unitary_conj_of_starAlgEquiv {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    (α : Matrix N N ℂ ≃ₐ[ℂ] Matrix N N ℂ)
    (hstar : ∀ M : Matrix N N ℂ, α (Matrix.conjTranspose M) = Matrix.conjTranspose (α M)) :
    ∃ U ∈ Matrix.unitaryGroup N ℂ, ∀ M : Matrix N N ℂ, α M = U * M * Matrix.conjTranspose U := by
  obtain ⟨u, hu⟩ := TauCeti.exists_unit_conj_of_algEquiv ℂ α
  obtain ⟨i₀⟩ := ‹Nonempty N›
  let uM : Matrix N N ℂ := (u : Matrix N N ℂ)
  let uInv : Matrix N N ℂ := (↑u⁻¹ : Matrix N N ℂ)
  have hu1 : uM * uInv = 1 := Units.mul_inv u
  have hu2 : uInv * uM = 1 := Units.inv_mul u
  have hcomm : ∀ M : Matrix N N ℂ,
      (Matrix.conjTranspose uM * uM) * M = M * (Matrix.conjTranspose uM * uM) := fun M ↦ by
    have hM := hstar (Matrix.conjTranspose M)
    rw [Matrix.conjTranspose_conjTranspose, hu, hu, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hM
    change uM * M * uInv = uInv.conjTranspose * (M * uM.conjTranspose) at hM
    have h1 := congrArg (fun X : Matrix N N ℂ ↦ Matrix.conjTranspose uM * X * uM) hM
    have hadj_inv : Matrix.conjTranspose uM * Matrix.conjTranspose uInv = 1 := by
      rw [← Matrix.conjTranspose_mul, hu2, Matrix.conjTranspose_one]
    have hlhs : Matrix.conjTranspose uM * (uM * M * uInv) * uM =
        (Matrix.conjTranspose uM * uM) * M := by simp only [Matrix.mul_assoc, hu2, Matrix.mul_one]
    have hrhs : Matrix.conjTranspose uM *
        (Matrix.conjTranspose uInv * (M * Matrix.conjTranspose uM)) * uM =
        M * (Matrix.conjTranspose uM * uM) := by
      calc _ = (Matrix.conjTranspose uM * Matrix.conjTranspose uInv) * M *
              (Matrix.conjTranspose uM * uM) := by simp only [Matrix.mul_assoc]
        _ = M * (Matrix.conjTranspose uM * uM) := by rw [hadj_inv, Matrix.one_mul]
    rwa [hlhs, hrhs] at h1
  have hcent : Matrix.conjTranspose uM * uM ∈ Subalgebra.center ℂ (Matrix N N ℂ) :=
    Subalgebra.mem_center_iff.mpr fun M ↦ (hcomm M).symm
  rw [Algebra.IsCentral.center_eq_bot ℂ (Matrix N N ℂ), Algebra.mem_bot] at hcent
  obtain ⟨c, hc⟩ := hcent
  rw [Algebra.algebraMap_eq_smul_one] at hc
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) uM
  let Tinv := Matrix.toEuclideanCLM (𝕜 := ℂ) uInv
  let e₀ : EuclideanSpace ℂ N := EuclideanSpace.single i₀ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he₀_norm; norm_num at he₀_norm
  have hTe₀_ne : T e₀ ≠ 0 := fun h0 ↦ by
    have h1 : Tinv (T e₀) = e₀ := by
      dsimp only [Tinv, T]
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
        ← map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)), hu2, map_one, one_apply_eq_self]
    rw [h0, map_zero] at h1; exact he₀_ne h1.symm
  have hc_inner : ⟪T e₀, T e₀⟫_ℂ = c := by
    have hadj : ContinuousLinearMap.adjoint T =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.conjTranspose uM) := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star (Matrix.toEuclideanCLM (𝕜 := ℂ)),
        Matrix.star_eq_conjTranspose]
    calc ⟪T e₀, T e₀⟫_ℂ = ⟪e₀, ContinuousLinearMap.adjoint T (T e₀)⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_right T e₀ _).symm
      _ = ⟪e₀, (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.conjTranspose uM * uM)) e₀⟫_ℂ := by
          rw [hadj]; dsimp only [T]
          rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
            ← map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ))]
      _ = ⟪e₀, c • e₀⟫_ℂ := by
          rw [← hc, map_smul, map_one, smul_apply, one_apply_eq_self]
      _ = c := by rw [inner_smul_right, inner_self_eq_norm_sq_to_K, he₀_norm]; simp
  let r : ℝ := ‖T e₀‖
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hTe₀_ne).ne'
  have hc_eq : c = (r : ℂ) ^ 2 := by rw [← hc_inner, inner_self_eq_norm_sq_to_K]; rfl
  have hu_adj : Matrix.conjTranspose uM = c • uInv := by
    calc Matrix.conjTranspose uM = (Matrix.conjTranspose uM * uM) * uInv := by
          simp only [Matrix.mul_assoc, hu1, Matrix.mul_one]
      _ = c • uInv := by rw [← hc, Algebra.smul_mul_assoc, Matrix.one_mul]
  let U : Matrix N N ℂ := ((r : ℂ)⁻¹) • uM
  have hscale : (r : ℂ)⁻¹ * ((r : ℂ)⁻¹ * (r : ℂ) ^ 2) = 1 := by field_simp [hr_ne]
  have hconj_r : star ((r : ℂ)⁻¹) = (r : ℂ)⁻¹ := by simp
  have hU_mul : Matrix.conjTranspose U * U = 1 := by
    dsimp only [U]
    rw [Matrix.conjTranspose_smul, hconj_r, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_smul, ← hc, smul_smul, hc_eq, mul_assoc ((r : ℂ)⁻¹), hscale, one_smul]
  refine ⟨U, Matrix.mem_unitaryGroup_iff'.mpr hU_mul, fun M ↦ ?_⟩
  dsimp only [U]
  rw [Matrix.conjTranspose_smul, hconj_r, hu_adj, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, Algebra.mul_smul_comm, smul_smul, smul_smul, hc_eq,
    mul_assoc ((r : ℂ)⁻¹), hscale, one_smul]
  exact hu M

/-- Existence of a unitary matrix `K` implementing the twist automorphism `ρ` by conjugation. -/
theorem exists_unitary_twist_implementer {d : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    [Nonempty N] {g : LinearMap.BilinForm ℝ V} (e : Module.Basis (Fin d) ℝ V) {sig : Fin d → ℝ}
    (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hadj : IsSignedHermitianRep g e sig Ψ) :
    ∃ K ∈ Matrix.unitaryGroup N ℂ, ∀ x : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ),
      Ψ (cliffordTwistAlg e hsig he x) = K * Ψ x * Matrix.conjTranspose K := by
  let α := Ψ.symm.trans ((cliffordTwistAlg e hsig he).trans Ψ)
  obtain ⟨K, hK, hKα⟩ := exists_unitary_conj_of_starAlgEquiv α
    (cliffordTwistAlg_conjTranspose e hsig he Ψ hadj)
  exact ⟨K, hK, fun x ↦ by simpa [α] using hKα (Ψ x)⟩

/-- Existence of a unitary matrix `Γ` implementing the grading automorphism `χ` by conjugation. -/
theorem exists_unitary_grading_implementer {d : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    [Nonempty N] {g : LinearMap.BilinForm ℝ V} (e : Module.Basis (Fin d) ℝ V) {sig : Fin d → ℝ}
    (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hadj : IsSignedHermitianRep g e sig Ψ) :
    ∃ Γ ∈ Matrix.unitaryGroup N ℂ, ∀ x : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ),
      Ψ (cliffordGradingAlg (bilinQuadForm g) x) = Γ * Ψ x * Matrix.conjTranspose Γ := by
  let α := Ψ.symm.trans ((cliffordGradingAlg (bilinQuadForm g)).trans Ψ)
  obtain ⟨Γ, hΓ, hΓα⟩ := exists_unitary_conj_of_starAlgEquiv α
    (cliffordGradingAlg_conjTranspose e hsig he Ψ hadj)
  exact ⟨Γ, hΓ, fun x ↦ by simpa [α] using hΓα (Ψ x)⟩

/-- Existence of a unitary matrix `C` implementing charge conjugation `κ` by conjugation. -/
theorem exists_unitary_charge_implementer {d : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    [Nonempty N] {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm) (e : Module.Basis (Fin d) ℝ V)
    {sig : Fin d → ℝ} (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hadj : IsSignedHermitianRep g e sig Ψ) (hconj : IsConjInvariantRep (bilinQuadForm g) Ψ) :
    ∃ C ∈ Matrix.unitaryGroup N ℂ, ∀ x : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ),
      Ψ (cliffordChargeAlg hg Ψ hconj x) = C * Ψ x * Matrix.conjTranspose C := by
  let α := Ψ.symm.trans ((cliffordChargeAlg hg Ψ hconj).trans Ψ)
  obtain ⟨C, hC, hCα⟩ := exists_unitary_conj_of_starAlgEquiv α
    (cliffordChargeAlg_conjTranspose hg e hsig he Ψ hadj hconj)
  exact ⟨C, hC, fun x ↦ by simpa [α] using hCα (Ψ x)⟩

/-- Antiunitary charge-conjugation operator `J := C ∘ cc` on `EuclideanSpace ℂ N` associated to a
unitary matrix `C`. -/
@[expose] def realOpOfMatrix {N : Type*} [Fintype N] [DecidableEq N]
    (C : Matrix N N ℂ) (hC : C ∈ Matrix.unitaryGroup N ℂ) :
    EuclideanSpace ℂ N ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ N where
  toFun x := Matrix.toEuclideanCLM (𝕜 := ℂ) C (coordConj N x)
  invFun x := coordConj N (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.conjTranspose C) x)
  left_inv x := by
    dsimp only
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
      ← map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)),
      conjTranspose_mul_self_of_mem_unitaryGroup hC, map_one,
      one_apply_eq_self, coordConj_coordConj]
  right_inv x := by
    dsimp only
    rw [coordConj_coordConj, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
      ← map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)),
      mul_conjTranspose_self_of_mem_unitaryGroup hC, map_one, one_apply_eq_self]
  map_add' x y := by rw [map_add, map_add]
  map_smul' c x := by rw [map_smulₛₗ, map_smul]
  norm_map' x := by
    have hU : Matrix.toEuclideanCLM (𝕜 := ℂ) C ∈
        unitary (EuclideanSpace ℂ N →L[ℂ] EuclideanSpace ℂ N) := by
      simp only [Unitary.mem_iff, ← map_star (Matrix.toEuclideanCLM (𝕜 := ℂ)), ← map_mul,
        ← map_one (Matrix.toEuclideanCLM (𝕜 := ℂ)), Matrix.star_eq_conjTranspose]
      exact ⟨congrArg _ (conjTranspose_mul_self_of_mem_unitaryGroup hC),
        congrArg _ (mul_conjTranspose_self_of_mem_unitaryGroup hC)⟩
    exact (Unitary.norm_map ⟨Matrix.toEuclideanCLM (𝕜 := ℂ) C, hU⟩ (coordConj N x)).trans
      ((coordConj N).norm_map x)

@[simp] theorem realOpOfMatrix_apply {N : Type*} [Fintype N] [DecidableEq N]
    (C : Matrix N N ℂ) (hC : C ∈ Matrix.unitaryGroup N ℂ) (x : EuclideanSpace ℂ N) :
    realOpOfMatrix C hC x = Matrix.toEuclideanCLM (𝕜 := ℂ) C (coordConj N x) := rfl

@[simp] theorem realOpOfMatrix_symm_apply {N : Type*} [Fintype N] [DecidableEq N]
    (C : Matrix N N ℂ) (hC : C ∈ Matrix.unitaryGroup N ℂ) (x : EuclideanSpace ℂ N) :
    (realOpOfMatrix C hC).symm x =
      coordConj N (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.conjTranspose C) x) := rfl

/-- The antiunitary operator `J = realOpOfMatrix C hC` anticommutes with every represented real
Clifford vector: `J (v ψ) = -v (J ψ)`. -/
theorem realOpOfMatrix_anticomm_realVec {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hconj : IsConjInvariantRep (bilinQuadForm g) Ψ) {C : Matrix N N ℂ}
    (hC : C ∈ Matrix.unitaryGroup N ℂ)
    (hCimpl : ∀ x : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ),
      Ψ (cliffordChargeAlg hg Ψ hconj x) = C * Ψ x * Matrix.conjTranspose C)
    (v : V) (ψ : EuclideanSpace ℂ N) :
    realOpOfMatrix C hC
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (Ψ (realVec (bilinQuadForm g) v)) ψ) =
      -Matrix.toEuclideanCLM (𝕜 := ℂ) (Ψ (realVec (bilinQuadForm g) v))
        (realOpOfMatrix C hC ψ) := by
  have hCw := hCimpl (realVec (bilinQuadForm g) (vecConjOfRep Ψ hconj v))
  rw [cliffordChargeAlg_realVec, vecConjOfRep_involutive, map_neg, vecConjOfRep_apply] at hCw
  have hCM : C * matConj (Ψ (realVec (bilinQuadForm g) v)) =
      -Ψ (realVec (bilinQuadForm g) v) * C := by
    calc C * matConj (Ψ (realVec (bilinQuadForm g) v))
        = (C * matConj (Ψ (realVec (bilinQuadForm g) v)) * Matrix.conjTranspose C) * C := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, conjTranspose_mul_self_of_mem_unitaryGroup hC,
            Matrix.mul_one]
      _ = -Ψ (realVec (bilinQuadForm g) v) * C := by rw [← hCw, neg_mul]
  have hcc : coordConj N
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (Ψ (realVec (bilinQuadForm g) v)) ψ) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (matConj (Ψ (realVec (bilinQuadForm g) v)))
        (coordConj N ψ) := by
    rw [← antiunitaryConjCLM_coordConj, TauCeti.SpectralTriple.antiunitaryConjCLM_apply,
      coordConj_symm, coordConj_coordConj]
  rw [realOpOfMatrix_apply, realOpOfMatrix_apply, hcc,
    ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
    ← map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)), hCM, neg_mul, map_neg, map_mul,
    neg_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

/-- Any unitary matrix `K` implementing the twist `ρ` satisfies `matConj K = exp(i θ') • K` for
some real angle `θ' : ℝ`. -/
theorem twist_matrix_conj_phase {d : ℕ} {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm) (e : Module.Basis (Fin d) ℝ V)
    {sig : Fin d → ℝ} (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hadj : IsSignedHermitianRep g e sig Ψ) (hconj : IsConjInvariantRep (bilinQuadForm g) Ψ)
    {K : Matrix N N ℂ} (hK : K ∈ Matrix.unitaryGroup N ℂ)
    (hKimpl : ∀ x : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ),
      Ψ (cliffordTwistAlg e hsig he x) = K * Ψ x * Matrix.conjTranspose K) :
    ∃ θ' : ℝ, matConj K = Complex.exp ((θ' : ℂ) * Complex.I) • K := by
  let Z := Matrix.conjTranspose K * matConj K
  have hZ_unit : Z ∈ Matrix.unitaryGroup N ℂ :=
    Submonoid.mul_mem _ (conjTranspose_mem_unitaryGroup hK) (matConj_mem_unitaryGroup_iff.mpr hK)
  have hK1 := conjTranspose_mul_self_of_mem_unitaryGroup hK
  have hZ1 := conjTranspose_mul_self_of_mem_unitaryGroup hZ_unit
  have hcomm_vec : ∀ w : V, Z * Ψ (realVec (bilinQuadForm g) w) =
      Ψ (realVec (bilinQuadForm g) w) * Z := fun w ↦ by
    let v := vecConjOfRep Ψ hconj w
    have hrel := (cliffordTwistAlg_realVec_conj_eq e hsig he Ψ hadj hconj v).2
    rw [show vecConjOfRep Ψ hconj v = w from vecConjOfRep_involutive Ψ hconj w,
      hKimpl, hKimpl, matConj_mul, matConj_mul, matConj_conjTranspose, vecConjOfRep_apply,
      matConj_matConj] at hrel
    have h1 := congrArg (fun X : Matrix N N ℂ ↦ Matrix.conjTranspose K * X * K) hrel
    have hlhs : Matrix.conjTranspose K *
        (K * Ψ (realVec (bilinQuadForm g) w) * Matrix.conjTranspose K) * K =
        Ψ (realVec (bilinQuadForm g) w) := by
      calc _ = (Matrix.conjTranspose K * K) * Ψ (realVec (bilinQuadForm g) w) *
              (Matrix.conjTranspose K * K) := by simp only [Matrix.mul_assoc]
        _ = Ψ (realVec (bilinQuadForm g) w) := by rw [hK1, Matrix.one_mul, Matrix.mul_one]
    have hrhs : Matrix.conjTranspose K *
        (matConj K * Ψ (realVec (bilinQuadForm g) w) * Matrix.conjTranspose (matConj K)) * K =
        Z * Ψ (realVec (bilinQuadForm g) w) * Matrix.conjTranspose Z := by
      simp only [Z, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hlhs, hrhs] at h1
    calc Z * Ψ (realVec (bilinQuadForm g) w)
        = (Z * Ψ (realVec (bilinQuadForm g) w) * Matrix.conjTranspose Z) * Z := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hZ1, Matrix.mul_one]
      _ = Ψ (realVec (bilinQuadForm g) w) * Z := by rw [← h1]
  have hmemZ :
      Ψ.symm Z ∈ Subalgebra.center ℂ (CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) := by
    rw [← cliffordCommutant_eq_center, mem_cliffordCommutant_iff]
    exact fun w ↦ Ψ.injective (by
      rw [_root_.map_mul Ψ, _root_.map_mul Ψ, Ψ.apply_symm_apply, hcomm_vec w])
  have hnd := (nondegenerate_baseChange_of_orthoBasis hg e hsig he).2
  have : FiniteDimensional ℂ (ℂ ⊗[ℝ] V) := Module.Finite.of_basis (complexVectorBasis e)
  have heven : Even (Module.finrank ℂ (ℂ ⊗[ℝ] V)) :=
    CliffordAlgebra.even_finrank_of_algEquiv_end
      ((bilinQuadForm g).baseChange ℂ) (Ψ.trans Matrix.toLinAlgEquiv')
  have : Algebra.IsCentral ℂ (CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) :=
    CliffordAlgebra.isCentral_of_even_finrank hnd heven
  rw [Algebra.IsCentral.center_eq_bot ℂ _, Algebra.mem_bot] at hmemZ
  obtain ⟨α, hα⟩ := hmemZ
  rw [Algebra.algebraMap_eq_smul_one] at hα
  have hαM : Z = α • 1 := by
    have h := congrArg Ψ hα; rw [Ψ.apply_symm_apply, map_smul, map_one] at h; exact h.symm
  obtain ⟨θ', rfl⟩ := exists_exp_angle_of_smul_one_mem_unitaryGroup hZ_unit hαM
  refine ⟨θ', ?_⟩
  calc matConj K = (K * Matrix.conjTranspose K) * matConj K := by
        rw [mul_conjTranspose_self_of_mem_unitaryGroup hK, Matrix.one_mul]
    _ = K * Z := by simp only [Z, Matrix.mul_assoc]
    _ = Complex.exp ((θ' : ℂ) * Complex.I) • K := by
        rw [hαM, Algebra.mul_smul_comm, Matrix.mul_one]

/-- Two unitary matrices implementing commuting automorphisms of `Cl(V, Q)` commute up to a
unit-modulus phase factor `exp(i θ)`. -/
theorem unitary_commute_phase_of_conj_comm {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    {Q : QuadraticForm ℝ V} (Ψ : CliffordAlgebra (Q.baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    {A B : Matrix N N ℂ} (hA : A ∈ Matrix.unitaryGroup N ℂ) (hB : B ∈ Matrix.unitaryGroup N ℂ)
    (hcomm : ∀ x : CliffordAlgebra (Q.baseChange ℂ),
      A * (B * Ψ x * Matrix.conjTranspose B) * Matrix.conjTranspose A =
        B * (A * Ψ x * Matrix.conjTranspose A) * Matrix.conjTranspose B) :
    ∃ θ : ℝ, A * B = Complex.exp ((θ : ℂ) * Complex.I) • (B * A) := by
  let Z := Matrix.conjTranspose A * Matrix.conjTranspose B * A * B
  have hZ_unit : Z ∈ Matrix.unitaryGroup N ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _
      (conjTranspose_mem_unitaryGroup hA) (conjTranspose_mem_unitaryGroup hB)) hA) hB
  have hA1 := conjTranspose_mul_self_of_mem_unitaryGroup hA
  have hB1 := conjTranspose_mul_self_of_mem_unitaryGroup hB
  have hZ1 := conjTranspose_mul_self_of_mem_unitaryGroup hZ_unit
  have hZ_comm : ∀ M : Matrix N N ℂ, Z * M = M * Z := fun M ↦ by
    obtain ⟨x, rfl⟩ := Ψ.surjective M
    have h2 := congrArg
      (fun X : Matrix N N ℂ ↦ Matrix.conjTranspose A * (Matrix.conjTranspose B * X * B) * A)
      (hcomm x)
    have hlhs : Matrix.conjTranspose A *
        (Matrix.conjTranspose B * (A * (B * Ψ x * Matrix.conjTranspose B) *
          Matrix.conjTranspose A) * B) * A = Z * Ψ x * Matrix.conjTranspose Z := by
      simp only [Z, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hrhs : Matrix.conjTranspose A *
        (Matrix.conjTranspose B * (B * (A * Ψ x * Matrix.conjTranspose A) *
          Matrix.conjTranspose B) * B) * A = Ψ x := by
      calc _ = Matrix.conjTranspose A *
              ((Matrix.conjTranspose B * B) * (A * Ψ x * Matrix.conjTranspose A) *
                (Matrix.conjTranspose B * B)) * A := by simp only [Matrix.mul_assoc]
        _ = (Matrix.conjTranspose A * A) * Ψ x * (Matrix.conjTranspose A * A) := by
              rw [hB1, Matrix.one_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Ψ x := by rw [hA1, Matrix.one_mul, Matrix.mul_one]
    rw [hlhs, hrhs] at h2
    calc Z * Ψ x = (Z * Ψ x) * (Matrix.conjTranspose Z * Z) := by rw [hZ1, Matrix.mul_one]
      _ = (Z * Ψ x * Matrix.conjTranspose Z) * Z := by
          rw [← mul_assoc (Z * Ψ x) (Matrix.conjTranspose Z) Z]
      _ = Ψ x * Z := by rw [h2]
  have hcent : Z ∈ Subalgebra.center ℂ (Matrix N N ℂ) :=
    Subalgebra.mem_center_iff.mpr fun M ↦ (hZ_comm M).symm
  rw [Algebra.IsCentral.center_eq_bot ℂ (Matrix N N ℂ), Algebra.mem_bot] at hcent
  obtain ⟨α, hα⟩ := hcent
  rw [Algebra.algebraMap_eq_smul_one] at hα
  obtain ⟨θ, rfl⟩ := exists_exp_angle_of_smul_one_mem_unitaryGroup hZ_unit hα.symm
  refine ⟨θ, ?_⟩
  calc A * B = (B * Matrix.conjTranspose B) * (A * B) := by
        rw [mul_conjTranspose_self_of_mem_unitaryGroup hB, Matrix.one_mul]
    _ = B * ((A * Matrix.conjTranspose A) * Matrix.conjTranspose B * A * B) := by
        rw [mul_conjTranspose_self_of_mem_unitaryGroup hA, Matrix.one_mul]
        simp only [Matrix.mul_assoc]
    _ = (B * A) * Z := by simp only [Z, Matrix.mul_assoc]
    _ = Complex.exp ((θ : ℂ) * Complex.I) • (B * A) := by rw [← hα]; simp

/-- Pairwise commutation up to unit-modulus phases for unitary implementers `(K, Γ, C)` of the
structural automorphisms `(ρ, χ, κ)`. -/
theorem structural_implementers_commute_up_to_phase {d : ℕ} {N : Type*} [Fintype N]
    [DecidableEq N] [Nonempty N] {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    (e : Module.Basis (Fin d) ℝ V) {sig : Fin d → ℝ} (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hadj : IsSignedHermitianRep g e sig Ψ) (hconj : IsConjInvariantRep (bilinQuadForm g) Ψ)
    {K Γ C : Matrix N N ℂ} (hK : K ∈ Matrix.unitaryGroup N ℂ) (hΓ : Γ ∈ Matrix.unitaryGroup N ℂ)
    (hC : C ∈ Matrix.unitaryGroup N ℂ)
    (hKimpl : ∀ x, Ψ (cliffordTwistAlg e hsig he x) = K * Ψ x * Matrix.conjTranspose K)
    (hΓimpl : ∀ x, Ψ (cliffordGradingAlg (bilinQuadForm g) x) = Γ * Ψ x * Matrix.conjTranspose Γ)
    (hCimpl : ∀ x, Ψ (cliffordChargeAlg hg Ψ hconj x) = C * Ψ x * Matrix.conjTranspose C) :
    (∃ θ₁ : ℝ, K * Γ = Complex.exp ((θ₁ : ℂ) * Complex.I) • (Γ * K)) ∧
    (∃ θ₂ : ℝ, K * C = Complex.exp ((θ₂ : ℂ) * Complex.I) • (C * K)) ∧
    (∃ θ₃ : ℝ, Γ * C = Complex.exp ((θ₃ : ℂ) * Complex.I) • (C * Γ)) :=
  ⟨unitary_commute_phase_of_conj_comm Ψ hK hΓ fun x ↦ by
      rw [← hΓimpl x, ← hKimpl _, cliffordTwistAlg_comm_cliffordGradingAlg, hΓimpl _, hKimpl x],
    unitary_commute_phase_of_conj_comm Ψ hK hC fun x ↦ by
      rw [← hCimpl x, ← hKimpl _,
        cliffordTwistAlg_comm_cliffordChargeAlg hg e hsig he Ψ hadj hconj, hCimpl _, hKimpl x],
    unitary_commute_phase_of_conj_comm Ψ hΓ hC fun x ↦ by
      rw [← hCimpl x, ← hΓimpl _, ← cliffordChargeAlg_comm_cliffordGradingAlg hg Ψ hconj,
        hCimpl _, hΓimpl x]⟩

end SkolemNoetherImplementers

/-! ### 2. Riemannian Case and Wick Rotation -/

section WickRotation

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- When all signature signs equal `+1`, the twist automorphism `ρ` is the identity automorphism
and the identity matrix `1` implements `ρ`. -/
theorem cliffordTwistAlg_eq_refl_of_all_pos {d : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    {g : LinearMap.BilinForm ℝ V} (e : Module.Basis (Fin d) ℝ V) {sig : Fin d → ℝ}
    (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0) (hpos : ∀ a : Fin d, sig a = 1)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ) :
    cliffordTwistAlg e hsig he = AlgEquiv.refl ∧
      ∀ x : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ), Ψ (cliffordTwistAlg e hsig he x) =
        (1 : Matrix N N ℂ) * Ψ x * Matrix.conjTranspose (1 : Matrix N N ℂ) := by
  have hrefl : cliffordTwistAlg e hsig he = AlgEquiv.refl :=
    cliffordAlgEquiv_ext_of_basis e fun a ↦ by simp [hpos a]
  exact ⟨hrefl, fun x ↦ by
    rw [hrefl, AlgEquiv.coe_refl, id_eq, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]⟩

/-- Wick-rotated Clifford generators `ê_a = e_a` (`sig a = 1`) and `ê_a = i e_a` (`sig a ≠ 1`) in
`CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)`. -/
def wickVec {d : ℕ} {g : LinearMap.BilinForm ℝ V}
    (e : Module.Basis (Fin d) ℝ V) (sig : Fin d → ℝ) (a : Fin d) :
    CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) :=
  (if sig a = 1 then (1 : ℂ) else Complex.I) • realVec (bilinQuadForm g) (e a)

/-- Definitional unfolding of `wickVec`. -/
theorem wickVec_def {d : ℕ} {g : LinearMap.BilinForm ℝ V}
    (e : Module.Basis (Fin d) ℝ V) (sig : Fin d → ℝ) (a : Fin d) :
    wickVec (g := g) e sig a =
      (if sig a = 1 then (1 : ℂ) else Complex.I) • realVec (bilinQuadForm g) (e a) := by rfl

/-- The Wick-rotated generators satisfy the positive-definite Euclidean Clifford relations
`ê_a ê_b + ê_b ê_a = 2 δ_{ab} 1`. -/
theorem wickVec_mul_add_mul_wickVec {d : ℕ} {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    (e : Module.Basis (Fin d) ℝ V) {sig : Fin d → ℝ} (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0) (a b : Fin d) :
    wickVec (g := g) e sig a * wickVec (g := g) e sig b +
        wickVec (g := g) e sig b * wickVec (g := g) e sig a =
      (if a = b then (2 : ℂ) else 0) •
        (1 : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) := by
  rw [wickVec_def, wickVec_def]
  by_cases hab : a = b
  · subst hab
    rcases (PseudoEuclidean.isCausalSignVec_iff_eq_one_or_neg_one.mp hsig a) with hs | hs
    · simp only [hs, ↓reduceIte, one_smul]
      rw [realVec_mul_add_mul_realVec hg, he a a, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hs]
      norm_num
    · have hne : sig a ≠ 1 := by rw [hs]; norm_num
      simp only [hne, ↓reduceIte, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_add]
      rw [realVec_mul_add_mul_realVec hg, he a a, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        hs, smul_smul, smul_smul, Complex.I_mul_I]
      norm_num
  · simp only [hab, ↓reduceIte, zero_smul]
    by_cases hsa : sig a = 1 <;> by_cases hsb : sig b = 1 <;>
      simp only [hsa, hsb, ↓reduceIte, one_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        ← smul_add] <;>
      rw [realVec_mul_add_mul_realVec hg, he a b, ite_eq_right_iff.mpr (fun h ↦ absurd h hab)] <;>
      simp

/-- Under a signed-Hermitian representation `Ψ`, each Wick-rotated generator `Ψ(ê_a)` is both
unitary and Hermitian. -/
theorem wickVec_unitary_and_hermitian {d : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm) (e : Module.Basis (Fin d) ℝ V) {sig : Fin d → ℝ}
    (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hadj : IsSignedHermitianRep g e sig Ψ) (a : Fin d) :
    Ψ (wickVec (g := g) e sig a) ∈ Matrix.unitaryGroup N ℂ ∧
      Matrix.conjTranspose (Ψ (wickVec (g := g) e sig a)) = Ψ (wickVec (g := g) e sig a) := by
  have hherm : Matrix.conjTranspose (Ψ (wickVec (g := g) e sig a)) =
      Ψ (wickVec (g := g) e sig a) := by
    rw [wickVec_def, map_smul, Matrix.conjTranspose_smul, hadj a]
    rcases (PseudoEuclidean.isCausalSignVec_iff_eq_one_or_neg_one.mp hsig a) with hs | hs
    · simp [hs]
    · rw [hs, ite_eq_right_iff.mpr (by intro h; norm_num at h), Complex.star_def,
        Complex.conj_I, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, smul_neg, neg_smul,
        neg_neg]
  have hsq : Ψ (wickVec (g := g) e sig a) * Ψ (wickVec (g := g) e sig a) = 1 := by
    have h := congrArg Ψ (wickVec_mul_add_mul_wickVec hg e hsig he a a)
    simp only [↓reduceIte, map_mul, map_smul, map_one, ← two_smul ℂ] at h
    exact smul_right_injective (Matrix N N ℂ) (by norm_num : (2 : ℂ) ≠ 0) h
  exact ⟨Matrix.mem_unitaryGroup_iff'.mpr (by rw [Matrix.star_eq_conjTranspose, hherm, hsq]), hherm⟩

/-- Standard positive-definite Euclidean quadratic form on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def euclidQuadForm (d : ℕ) : QuadraticForm ℝ (EuclideanSpace ℝ (Fin d)) :=
  bilinQuadForm (innerₛₗ ℝ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ)

/-- Definitional unfolding of `euclidQuadForm`. -/
theorem euclidQuadForm_def (d : ℕ) : euclidQuadForm d =
    bilinQuadForm (innerₛₗ ℝ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) :=
  rfl

@[simp] theorem euclidQuadForm_apply (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    euclidQuadForm d v = ⟪v, v⟫_ℝ := rfl

private def wickUnits {d : ℕ} (sig : Fin d → ℝ) (a : Fin d) : ℂˣ :=
  if sig a = 1 then 1 else Units.mk0 Complex.I Complex.I_ne_zero

private def wickLinearEquiv {d : ℕ} (e : Module.Basis (Fin d) ℝ V) (sig : Fin d → ℝ) :
    (ℂ ⊗[ℝ] EuclideanSpace ℝ (Fin d)) ≃ₗ[ℂ] (ℂ ⊗[ℝ] V) :=
  (complexVectorBasis (EuclideanSpace.basisFun (Fin d) ℝ).toBasis).equiv
    ((complexVectorBasis e).unitsSMul (wickUnits sig)) (Equiv.refl _)

private theorem inner_euclidBasis_eq_ite' (d : ℕ) (a b : Fin d) :
    ⟪(EuclideanSpace.basisFun (Fin d) ℝ).toBasis a,
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis b⟫_ℝ = if a = b then (1 : ℝ) else 0 := by
  have horth := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal
  rw [OrthonormalBasis.coe_toBasis]
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), real_inner_self_eq_norm_sq, horth.1 a, one_pow]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab)]; exact horth.2 hab

private theorem wickLinearEquiv_map_app {d : ℕ} {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    (e : Module.Basis (Fin d) ℝ V) {sig : Fin d → ℝ} (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0)
    (x : ℂ ⊗[ℝ] EuclideanSpace ℝ (Fin d)) :
    (bilinQuadForm g).baseChange ℂ (wickLinearEquiv e sig x) =
      (euclidQuadForm d).baseChange ℂ x := by
  let eEuclid := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let bEuclid := complexVectorBasis eEuclid
  let bV := complexVectorBasis e
  have hApply : ∀ a : Fin d, wickLinearEquiv e sig (bEuclid a) = (wickUnits sig a : ℂ) • bV a :=
    fun a ↦ by
      dsimp only [wickLinearEquiv, bEuclid, bV]
      rw [Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.unitsSMul_apply, Units.smul_def]
  have hEu : ∀ a b : Fin d,
      QuadraticMap.associated ((euclidQuadForm d).baseChange ℂ) (bEuclid a) (bEuclid b) =
        if a = b then (1 : ℂ) else 0 := fun a b ↦ by
    rw [euclidQuadForm_def,
      associated_baseChange_complexVectorBasis (g := innerₛₗ ℝ) ⟨fun u v ↦ real_inner_comm v u⟩
        eEuclid (sig := fun _ ↦ (1 : ℝ)) (inner_euclidBasis_eq_ite' d)]
    split_ifs <;> norm_num
  have hL_basis : ∀ a b : Fin d,
      QuadraticMap.associated ((bilinQuadForm g).baseChange ℂ)
          (wickLinearEquiv e sig (bEuclid a)) (wickLinearEquiv e sig (bEuclid b)) =
        QuadraticMap.associated ((euclidQuadForm d).baseChange ℂ) (bEuclid a) (bEuclid b) := by
    intro a b
    rw [hApply a, hApply b, LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul,
      associated_baseChange_complexVectorBasis hg e he, hEu]
    by_cases hab : a = b
    · subst hab
      rcases (PseudoEuclidean.isCausalSignVec_iff_eq_one_or_neg_one.mp hsig a) with hs | hs
      · have hu : (wickUnits sig a : ℂ) = 1 := by simp [wickUnits, hs]
        simp [hu, hs]
      · have hne : sig a ≠ 1 := by rw [hs]; norm_num
        have hu : (wickUnits sig a : ℂ) = Complex.I := by simp [wickUnits, hne]
        simp [hu, hs]
    · simp [hab]
  have hx : x = ∑ a : Fin d, bEuclid.repr x a • bEuclid a := (bEuclid.sum_repr x).symm
  have h1 : QuadraticMap.associated ((bilinQuadForm g).baseChange ℂ)
      (wickLinearEquiv e sig x) (wickLinearEquiv e sig x) =
      QuadraticMap.associated ((euclidQuadForm d).baseChange ℂ) x x := by
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hL_basis]
  rwa [QuadraticMap.associated_eq_self_apply, QuadraticMap.associated_eq_self_apply] at h1

private def wickIsometryEquiv {d : ℕ} {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    (e : Module.Basis (Fin d) ℝ V) {sig : Fin d → ℝ} (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0) :
    ((euclidQuadForm d).baseChange ℂ).IsometryEquiv ((bilinQuadForm g).baseChange ℂ) where
  toLinearEquiv := wickLinearEquiv e sig
  map_app' := wickLinearEquiv_map_app hg e hsig he

/-- Canonical `ℂ`-algebra isomorphism `Cl(ℝ^d, +) ≃ₐ[ℂ] Cl(V, g)` induced by the Wick rotation
sending Euclidean basis vectors to `wickVec e sig a`. -/
def wickCliffordIso {d : ℕ} {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    (e : Module.Basis (Fin d) ℝ V) {sig : Fin d → ℝ} (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0) :
    CliffordAlgebra ((euclidQuadForm d).baseChange ℂ) ≃ₐ[ℂ]
      CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) :=
  CliffordAlgebra.equivOfIsometry (wickIsometryEquiv hg e hsig he)

theorem wickCliffordIso_realVec_basis {d : ℕ} {g : LinearMap.BilinForm ℝ V}
    (hg : g.IsSymm) (e : Module.Basis (Fin d) ℝ V) {sig : Fin d → ℝ}
    (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0) (a : Fin d) :
    wickCliffordIso hg e hsig he
        (realVec (euclidQuadForm d) ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis a)) =
      wickVec (g := g) e sig a := by
  rw [realVec_apply, wickCliffordIso, CliffordAlgebra.equivOfIsometry_apply,
    CliffordAlgebra.map_apply_ι]
  change CliffordAlgebra.ι ((bilinQuadForm g).baseChange ℂ)
    (wickLinearEquiv e sig ((1 : ℂ) ⊗ₜ[ℝ] (EuclideanSpace.basisFun (Fin d) ℝ).toBasis a)) = _
  rw [← complexVectorBasis_apply, wickLinearEquiv, Module.Basis.equiv_apply, Equiv.refl_apply,
    Module.Basis.unitsSMul_apply, Units.smul_def, complexVectorBasis_apply, map_smul, wickVec_def,
    realVec_apply]
  by_cases hs : sig a = 1 <;> simp [wickUnits, hs]

@[simp] theorem wickCliffordIso_realVec_single {d : ℕ} {g : LinearMap.BilinForm ℝ V}
    (hg : g.IsSymm) (e : Module.Basis (Fin d) ℝ V) {sig : Fin d → ℝ}
    (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0) (a : Fin d) :
    wickCliffordIso hg e hsig he (realVec (euclidQuadForm d) (EuclideanSpace.single a 1)) =
      wickVec (g := g) e sig a := by
  simpa using wickCliffordIso_realVec_basis hg e hsig he a

/-- Under signed-Hermiticity and conjugation invariance of `Ψ`, the pulled-back Euclidean
representation `(wickCliffordIso hg e hsig he).trans Ψ` is conjugation-invariant. -/
theorem wick_rep_conj_closed {d : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm) (e : Module.Basis (Fin d) ℝ V) {sig : Fin d → ℝ}
    (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hadj : IsSignedHermitianRep g e sig Ψ) (hconj : IsConjInvariantRep (bilinQuadForm g) Ψ) :
    IsConjInvariantRep (euclidQuadForm d) ((wickCliffordIso hg e hsig he).trans Ψ) := by
  rw [isConjInvariantRep_iff]; intro w
  let eEuclid := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let iso := wickCliffordIso hg e hsig he
  let Ψhat := iso.trans Ψ
  have hiso_b : ∀ b : Fin d, Ψhat (realVec (euclidQuadForm d) (eEuclid b)) =
      Ψ (wickVec (g := g) e sig b) := fun b ↦ by
    change Ψ (iso (realVec (euclidQuadForm d) (eEuclid b))) = _; rw [wickCliffordIso_realVec_basis]
  have hbasis : ∀ a : Fin d, ∃ wa : EuclideanSpace ℝ (Fin d),
      matConj (Ψhat (realVec (euclidQuadForm d) (eEuclid a))) =
        Ψhat (realVec (euclidQuadForm d) wa) := fun a ↦ by
    let vbar := vecConjOfRep Ψ hconj (e a)
    have hcomm_a := vecConjOfRep_commute_twistVec e hsig he Ψ hadj hconj (e a)
    rw [twistVec_basis e hsig a, map_smul] at hcomm_a
    have hsig_eq : ∀ b : Fin d, sig b * e.repr vbar b = sig a * e.repr vbar b := fun b ↦ by
      have h1 := congrArg (fun u : V ↦ e.repr u b) hcomm_a
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, twistVec_repr] at h1; exact h1.symm
    have hvbar : vbar = ∑ b : Fin d, e.repr vbar b • e b := (e.sum_repr vbar).symm
    by_cases hsa : sig a = 1
    · refine ⟨∑ b : Fin d, e.repr vbar b • eEuclid b, ?_⟩
      rw [hiso_b a, wickVec_def, ite_eq_left_iff.mpr (fun h ↦ absurd hsa h), one_smul,
        ← vecConjOfRep_apply Ψ hconj (e a)]
      change Ψ (realVec (bilinQuadForm g) vbar) = _
      conv_lhs => rw [hvbar]
      rw [map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [realVec_smul_eq_complex_smul, realVec_smul_eq_complex_smul, map_smul, map_smul,
        hiso_b b, wickVec_def]
      by_cases hsb : sig b = 1
      · simp [hsb]
      · have hsb_neg :=
          (PseudoEuclidean.isCausalSignVec_iff_eq_one_or_neg_one.mp hsig b).resolve_left hsb
        have hb0 : e.repr vbar b = 0 := by have h := hsig_eq b; rw [hsa, hsb_neg] at h; linarith
        simp [hb0]
    · refine ⟨∑ b : Fin d, (-e.repr vbar b) • eEuclid b, ?_⟩
      have hsa_neg :=
        (PseudoEuclidean.isCausalSignVec_iff_eq_one_or_neg_one.mp hsig a).resolve_left hsa
      rw [hiso_b a, wickVec_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hsa), map_smul,
        matConj_smul, Complex.star_def, Complex.conj_I, ← vecConjOfRep_apply Ψ hconj (e a)]
      change (-Complex.I) • Ψ (realVec (bilinQuadForm g) vbar) = _
      conv_lhs => rw [hvbar]
      rw [map_sum, map_sum, map_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [realVec_smul_eq_complex_smul, realVec_smul_eq_complex_smul, map_smul, map_smul,
        hiso_b b, wickVec_def]
      by_cases hsb : sig b = 1
      · have hb0 : e.repr vbar b = 0 := by have h := hsig_eq b; rw [hsa_neg, hsb] at h; linarith
        simp [hb0]
      · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hsb), map_smul, Complex.ofReal_neg,
          neg_smul]
        rw [smul_smul, smul_smul, mul_comm Complex.I]
  refine ⟨∑ a : Fin d, eEuclid.repr w a • (hbasis a).choose, ?_⟩
  have hw : w = ∑ a : Fin d, eEuclid.repr w a • eEuclid a := (eEuclid.sum_repr w).symm
  conv_lhs => rw [hw]
  rw [map_sum, map_sum, map_sum, map_sum, matConj_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [realVec_smul_eq_complex_smul, realVec_smul_eq_complex_smul, map_smul, map_smul,
    matConj_smul, Complex.star_def, Complex.conj_ofReal]
  congr 1
  exact (hbasis a).choose_spec

private theorem isSymm_inner_euclid (d : ℕ) :
    LinearMap.BilinForm.IsSymm
      (innerₛₗ ℝ : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin d))) :=
  ⟨fun u v ↦ real_inner_comm v u⟩

/-- Wick-rotated Euclidean charge-conjugation automorphism `κ̂` transported to
`CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)` via `wickCliffordIso`. -/
def cliffordWickChargeAlg {d : ℕ} {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm) (e : Module.Basis (Fin d) ℝ V) {sig : Fin d → ℝ}
    (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hadj : IsSignedHermitianRep g e sig Ψ) (hconj : IsConjInvariantRep (bilinQuadForm g) Ψ) :
    CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ]
      CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) :=
  let iso := wickCliffordIso hg e hsig he
  let κhatEuclid := cliffordChargeAlg
    (g := (innerₛₗ ℝ : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin d))))
    (isSymm_inner_euclid d) (iso.trans Ψ) (wick_rep_conj_closed hg e hsig he Ψ hadj hconj)
  iso.symm.trans (κhatEuclid.trans iso)

@[simp] theorem cliffordWickChargeAlg_wickVec {d : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    [Nonempty N] {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm) (e : Module.Basis (Fin d) ℝ V)
    {sig : Fin d → ℝ} (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hadj : IsSignedHermitianRep g e sig Ψ) (hconj : IsConjInvariantRep (bilinQuadForm g) Ψ)
    (a : Fin d) :
    Ψ (cliffordWickChargeAlg hg e hsig he Ψ hadj hconj (wickVec (g := g) e sig a)) =
      -matConj (Ψ (wickVec (g := g) e sig a)) := by
  let eEuclid := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let iso := wickCliffordIso hg e hsig he
  let Ψhat : CliffordAlgebra ((bilinQuadForm
      (innerₛₗ ℝ : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin d)))).baseChange ℂ) ≃ₐ[ℂ]
      Matrix N N ℂ := iso.trans Ψ
  have hconj_hat : IsConjInvariantRep
      (bilinQuadForm (innerₛₗ ℝ : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin d)))) Ψhat :=
    wick_rep_conj_closed hg e hsig he Ψ hadj hconj
  rw [← wickCliffordIso_realVec_basis hg e hsig he a]
  change Ψ (iso (cliffordChargeAlg
    (g := (innerₛₗ ℝ : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin d))))
    (isSymm_inner_euclid d) Ψhat hconj_hat
    (iso.symm (iso (realVec (euclidQuadForm d) (eEuclid a)))))) = _
  rw [iso.symm_apply_apply]
  have hcl := cliffordChargeAlg_realVec
    (g := (innerₛₗ ℝ : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin d))))
    (isSymm_inner_euclid d) Ψhat hconj_hat (eEuclid a)
  calc Ψhat (cliffordChargeAlg
        (g := (innerₛₗ ℝ : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin d))))
        (isSymm_inner_euclid d) Ψhat hconj_hat
        (realVec (bilinQuadForm (innerₛₗ ℝ)) (eEuclid a)))
      = Ψhat (-realVec (bilinQuadForm (innerₛₗ ℝ))
          (vecConjOfRep Ψhat hconj_hat (eEuclid a))) := congrArg Ψhat hcl
    _ = -matConj (Ψhat (realVec (bilinQuadForm (innerₛₗ ℝ)) (eEuclid a))) := by
        rw [map_neg, vecConjOfRep_apply]
    _ = _ := rfl

/-- Factorization `κ = κ̂ ∘ ρ = ρ ∘ κ̂` of pseudo-Riemannian charge conjugation into the
Wick-rotated Euclidean charge conjugation `κ̂` and the structural twist `ρ`. -/
theorem propRealPseudo {d : ℕ} {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm) (e : Module.Basis (Fin d) ℝ V) {sig : Fin d → ℝ}
    (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hadj : IsSignedHermitianRep g e sig Ψ) (hconj : IsConjInvariantRep (bilinQuadForm g) Ψ)
    (x : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) :
    cliffordChargeAlg hg Ψ hconj x =
      cliffordWickChargeAlg hg e hsig he Ψ hadj hconj (cliffordTwistAlg e hsig he x) ∧
    cliffordChargeAlg hg Ψ hconj x =
      cliffordTwistAlg e hsig he (cliffordWickChargeAlg hg e hsig he Ψ hadj hconj x) := by
  let κ := cliffordChargeAlg hg Ψ hconj
  let κhat := cliffordWickChargeAlg hg e hsig he Ψ hadj hconj
  let ρ := cliffordTwistAlg e hsig he
  have hbasis_κhat : ∀ a : Fin d, Ψ (κhat (realVec (bilinQuadForm g) (e a))) =
      (sig a : ℂ) • Ψ (κ (realVec (bilinQuadForm g) (e a))) := fun a ↦ by
    by_cases hsa : sig a = 1
    · have hw : wickVec (g := g) e sig a = realVec (bilinQuadForm g) (e a) := by
        simp [wickVec_def, hsa]
      dsimp only [κhat, κ]
      rw [← hw, cliffordWickChargeAlg_wickVec, hw, cliffordChargeAlg_realVec, map_neg,
        vecConjOfRep_apply, hsa, Complex.ofReal_one, one_smul]
    · have hsa_neg :=
        (PseudoEuclidean.isCausalSignVec_iff_eq_one_or_neg_one.mp hsig a).resolve_left hsa
      have hw : realVec (bilinQuadForm g) (e a) = (-Complex.I) • wickVec (g := g) e sig a := by
        simp [wickVec_def, hsa, smul_smul, Complex.I_mul_I]
      have hlhs : Ψ (κhat (realVec (bilinQuadForm g) (e a))) =
          matConj (Ψ (realVec (bilinQuadForm g) (e a))) := by
        conv_lhs => rw [hw]
        rw [_root_.map_smul κhat, _root_.map_smul Ψ]
        dsimp only [κhat]
        rw [cliffordWickChargeAlg_wickVec, wickVec_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hsa),
          _root_.map_smul Ψ, matConj_smul, Complex.star_def, Complex.conj_I]
        simp only [neg_smul, neg_neg, smul_smul]
        rw [neg_mul, Complex.I_mul_I, neg_neg, one_smul]
      have hrhs : (sig a : ℂ) • Ψ (κ (realVec (bilinQuadForm g) (e a))) =
          matConj (Ψ (realVec (bilinQuadForm g) (e a))) := by
        dsimp only [κ]
        rw [cliffordChargeAlg_realVec, map_neg, vecConjOfRep_apply, hsa_neg, Complex.ofReal_neg,
          Complex.ofReal_one, neg_one_smul, neg_neg]
      exact hlhs.trans hrhs.symm
  have h1 : κ = ρ.trans κhat := cliffordAlgEquiv_ext_of_basis e fun a ↦ Ψ.injective <| by
    change Ψ (κ (realVec (bilinQuadForm g) (e a))) = Ψ (κhat (ρ (realVec (bilinQuadForm g) (e a))))
    dsimp only [ρ]
    rw [cliffordTwistAlg_realVec_basis, _root_.map_smul κhat, _root_.map_smul Ψ, hbasis_κhat,
      smul_smul, ← Complex.ofReal_mul, hsig.mul_self a, Complex.ofReal_one, one_smul]
  have h2 : κ = κhat.trans ρ := cliffordAlgEquiv_ext_of_basis e fun a ↦ Ψ.injective <| by
    change Ψ (κ (realVec (bilinQuadForm g) (e a))) = Ψ (ρ (κhat (realVec (bilinQuadForm g) (e a))))
    have hκhat_val : κhat (realVec (bilinQuadForm g) (e a)) =
        (sig a : ℂ) • (-realVec (bilinQuadForm g) (vecConjOfRep Ψ hconj (e a))) := by
      apply Ψ.injective
      rw [hbasis_κhat a, show κ (realVec (bilinQuadForm g) (e a)) =
          -realVec (bilinQuadForm g) (vecConjOfRep Ψ hconj (e a)) from by
        dsimp only [κ]; exact cliffordChargeAlg_realVec hg Ψ hconj (e a),
        _root_.map_smul Ψ, _root_.map_neg Ψ]
    have hρ2 : Ψ (ρ (κhat (realVec (bilinQuadForm g) (e a)))) =
        (sig a : ℂ) • Ψ (κhat (realVec (bilinQuadForm g) (e a))) := by
      rw [hκhat_val, _root_.map_smul ρ, _root_.map_neg ρ, _root_.map_smul Ψ, _root_.map_neg Ψ,
        _root_.map_smul Ψ, _root_.map_neg Ψ]
      dsimp only [ρ]
      rw [cliffordTwistAlg_realVec, ← vecConjOfRep_commute_twistVec e hsig he Ψ hadj hconj (e a),
        twistVec_basis e hsig a, _root_.map_smul (vecConjOfRep Ψ hconj),
        realVec_smul_eq_complex_smul, _root_.map_smul Ψ]
      simp only [smul_neg]
    rw [hρ2, hbasis_κhat, smul_smul, ← Complex.ofReal_mul, hsig.mul_self a, Complex.ofReal_one,
      one_smul]
  exact ⟨AlgEquiv.congr_fun h1 x, AlgEquiv.congr_fun h2 x⟩

/-- If `K` and `Chat` are unitary matrices implementing `ρ` and `κ̂`, then `C := K * Chat` is
unitary and implements `κ`, and for a fundamental twist `K` the real operator factors as
`J = K ∘ Ĵ` (`twistedRealJ`). -/
theorem wickCharge_implementer_eq {d : ℕ} {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm) (e : Module.Basis (Fin d) ℝ V) {sig : Fin d → ℝ}
    (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hadj : IsSignedHermitianRep g e sig Ψ) (hconj : IsConjInvariantRep (bilinQuadForm g) Ψ)
    {K Chat : Matrix N N ℂ} (hK : K ∈ Matrix.unitaryGroup N ℂ)
    (hChat : Chat ∈ Matrix.unitaryGroup N ℂ)
    (hKimpl : ∀ x, Ψ (cliffordTwistAlg e hsig he x) = K * Ψ x * Matrix.conjTranspose K)
    (hChatImpl : ∀ x, Ψ (cliffordWickChargeAlg hg e hsig he Ψ hadj hconj x) =
      Chat * Ψ x * Matrix.conjTranspose Chat) :
    let hC : K * Chat ∈ Matrix.unitaryGroup N ℂ := Submonoid.mul_mem _ hK hChat
    (∀ x : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ), Ψ (cliffordChargeAlg hg Ψ hconj x) =
      (K * Chat) * Ψ x * Matrix.conjTranspose (K * Chat)) ∧
    (∀ (hKfund : IsFundamentalTwist (Matrix.toEuclideanCLM (𝕜 := ℂ) K)),
      realOpOfMatrix (K * Chat) hC =
        twistedRealJ (Matrix.toEuclideanCLM (𝕜 := ℂ) K) hKfund (realOpOfMatrix Chat hChat)) := by
  intro hC
  refine ⟨fun x ↦ ?_, fun _ ↦ ?_⟩
  · rw [(propRealPseudo hg e hsig he Ψ hadj hconj x).2, hKimpl, hChatImpl, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  · ext ψ; simp [realOpOfMatrix_apply, twistedRealJ_apply, map_mul]

/-- If `K * C = ε₂ • (C * K)` and `matConj K = ε' • K` with unit-modulus `ε'`
(`starRingEnd ℂ ε' * ε' = 1`), then `K ∘ J = (ε₂ * starRingEnd ℂ ε') • (J ∘ K)`. -/
theorem twist_comm_realOpOfMatrix_up_to_conj_phase {N : Type*} [Fintype N] [DecidableEq N]
    {K C : Matrix N N ℂ} (hC : C ∈ Matrix.unitaryGroup N ℂ)
    {ε₂ ε' : ℂ} (hKC : K * C = ε₂ • (C * K)) (hKbar : matConj K = ε' • K)
    (hε' : starRingEnd ℂ ε' * ε' = 1) (ψ : EuclideanSpace ℂ N) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) K (realOpOfMatrix C hC ψ) =
      (ε₂ * starRingEnd ℂ ε') • realOpOfMatrix C hC (Matrix.toEuclideanCLM (𝕜 := ℂ) K ψ) := by
  have hcc : coordConj N (Matrix.toEuclideanCLM (𝕜 := ℂ) K ψ) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (matConj K) (coordConj N ψ) := by
    rw [← antiunitaryConjCLM_coordConj, TauCeti.SpectralTriple.antiunitaryConjCLM_apply,
      coordConj_symm, coordConj_coordConj]
  rw [realOpOfMatrix_apply, realOpOfMatrix_apply, hcc, hKbar,
    ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
    ← map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)), hKC,
    ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
    ← map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)),
    Algebra.mul_smul_comm, map_smul, map_smul, smul_apply, smul_apply, smul_smul,
    mul_assoc, hε', mul_one]

/-- When `matConj K = ε' • K` with `ε' ^ 2 = 1` (so `ε' = ±1`) and `K * C = ε₂ • (C * K)`,
`K ∘ J = (ε₂ * ε') • (J ∘ K)` on `EuclideanSpace ℂ N`. -/
theorem twist_comm_realOpOfMatrix_up_to_phase {N : Type*} [Fintype N] [DecidableEq N]
    {K C : Matrix N N ℂ} (hC : C ∈ Matrix.unitaryGroup N ℂ)
    {ε₂ ε' : ℂ} (hKC : K * C = ε₂ • (C * K)) (hKbar : matConj K = ε' • K)
    (hε' : ε' ^ 2 = 1) (ψ : EuclideanSpace ℂ N) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) K (realOpOfMatrix C hC ψ) =
      (ε₂ * ε') • realOpOfMatrix C hC (Matrix.toEuclideanCLM (𝕜 := ℂ) K ψ) := by
  have hcc : coordConj N (Matrix.toEuclideanCLM (𝕜 := ℂ) K ψ) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (matConj K) (coordConj N ψ) := by
    rw [← antiunitaryConjCLM_coordConj, TauCeti.SpectralTriple.antiunitaryConjCLM_apply,
      coordConj_symm, coordConj_coordConj]
  have hsq : ε' * ε' = 1 := by simpa [sq] using hε'
  rw [realOpOfMatrix_apply, realOpOfMatrix_apply, hcc, hKbar,
    ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
    ← map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)), hKC,
    ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
    ← map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)),
    Algebra.mul_smul_comm, map_smul, map_smul, smul_apply, smul_apply, smul_smul,
    mul_assoc, hsq, mul_one]

end WickRotation

end Papers.arxiv_2502_18105
