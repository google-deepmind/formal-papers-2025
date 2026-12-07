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

public import Papers.arxiv_2502_18105.SkolemNoetherAndWick
public import TauCeti.LinearAlgebra.CliffordAlgebra.Pin.Action
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Action
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic

import Mathlib.LinearAlgebra.CliffordAlgebra.Inversion
import Mathlib.LinearAlgebra.CliffordAlgebra.Star
import TauCeti.LinearAlgebra.CliffordAlgebra.Reversal.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.ScalarTrace.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Basic

/-!
# Clifford Structural Invariance, `P(V, g)`, Twisted Adjoint, and `Pin(V, g)`

Formalization of the first half of Section 3.3 of Gaston Nieuviarts, *Emergence of Lorentz symmetry
from an almost-commutative twisted spectral triple* (`arXiv:2502.18105v3`), under standard Lean
axioms:

1. `GL(V)`-invariance of the structural relations and the inverse
   relation `x⁻¹ = α ρ(x†)` for inner Clifford automorphisms preserving `V`.
2. Invertible vectors `V^× = {v | g(v, v) ≠ 0}`, the group `P(V, g)`, the negative-signature
   count `q`, the twisted adjoint action `tad_x(y) = χ(x) y x⁻¹`, the unit
   sphere `S`, `Pin(V, g)`, and the canonical bridge to `CliffordAlgebra.pinGroup`,
   `CliffordAlgebra.spinGroup`, `CliffordAlgebra.pinToOrthogonal`, and
   `TauCeti.QuadraticMap.orthogonalGroup`.

## Main declarations

* `Papers.arxiv_2502_18105.gl_preserves_structural`,
  `Papers.arxiv_2502_18105.isVectorPreservingAut_isometry`,
  `Papers.arxiv_2502_18105.innerAutInv_eq_smul_twist_conjTranspose`
* `Papers.arxiv_2502_18105.isUnit_realVec_iff`,
  `Papers.arxiv_2502_18105.cliffordPGroup`, `Papers.arxiv_2502_18105.negNormCount`,
  `Papers.arxiv_2502_18105.twistedAdjointAct`, `Papers.arxiv_2502_18105.cliffordUnitSphere`,
  `Papers.arxiv_2502_18105.cliffordPinGroup`,
  `Papers.arxiv_2502_18105.prod_unitSphere_mem_spinGroup_iff`

## Source correspondence

* `Emergence_of_Lorentz_symmetry_from_an_almost-commutative_twisted_spectral_triple.tex`
  (`arXiv:2502.18105v3`), §3.3 (`L1208–1308`).

## Formalization Notes

None for this module.
-/

public section

noncomputable section

open Complex Matrix
open scoped InnerProductSpace ComplexStarModule Matrix TensorProduct

namespace Papers.arxiv_2502_18105

/-! ### 1. `GL(V)`-Invariance and Inner Automorphism Inverse Law (`L1208–1251`) -/

section GLInvarianceAndGh

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- `GL(V)`-invariance of the structural relations: every real linear
automorphism `φ : V ≃ₗ[ℝ] V` preserves the defining identities for `ρ`, `χ`, and `κ`, and
commutes with `-id` on `V`. -/
theorem gl_preserves_structural {d : ℕ} {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm) (e : Module.Basis (Fin d) ℝ V) {sig : Fin d → ℝ}
    (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hadj : IsSignedHermitianRep g e sig Ψ) (hconj : IsConjInvariantRep (bilinQuadForm g) Ψ)
    (φ : V ≃ₗ[ℝ] V) (v : V) :
    Ψ (cliffordTwistAlg e hsig he (realVec (bilinQuadForm g) (φ v))) =
        Matrix.conjTranspose (Ψ (realVec (bilinQuadForm g) (φ v))) ∧
      cliffordGradingAlg (bilinQuadForm g) (realVec (bilinQuadForm g) (φ v)) =
        -realVec (bilinQuadForm g) (φ v) ∧
      cliffordChargeAlg hg Ψ hconj (realVec (bilinQuadForm g) (φ v)) =
        -realVec (bilinQuadForm g) (vecConjOfRep Ψ hconj (φ v)) ∧
      realVec (bilinQuadForm g) (φ (-v)) = -realVec (bilinQuadForm g) (φ v) :=
  ⟨cliffordTwistAlg_realVec_eq_conjTranspose e hsig he Ψ hadj (φ v),
    cliffordGradingAlg_realVec (bilinQuadForm g) (φ v),
    cliffordChargeAlg_realVec hg Ψ hconj (φ v),
    by rw [map_neg, map_neg]⟩

/-- Every `g`-isometric linear automorphism `φ : V ≃ₗ[ℝ] V` lifts to a Clifford algebra
automorphism commuting with the grading `χ`. -/
theorem cliffordAlgOfBilinIsometry_comm_grading {g : LinearMap.BilinForm ℝ V}
    (φ : V ≃ₗ[ℝ] V) (hφ : ∀ u v : V, g (φ u) (φ v) = g u v)
    (x : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) :
    cliffordAlgOfBilinIsometry φ hφ (cliffordGradingAlg (bilinQuadForm g) x) =
      cliffordGradingAlg (bilinQuadForm g) (cliffordAlgOfBilinIsometry φ hφ x) := by
  have heq :
      (cliffordGradingAlg (bilinQuadForm g)).trans (cliffordAlgOfBilinIsometry φ hφ) =
        (cliffordAlgOfBilinIsometry φ hφ).trans (cliffordGradingAlg (bilinQuadForm g)) :=
    cliffordAlgEquiv_ext fun v ↦ by
      rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, cliffordGradingAlg_realVec,
        cliffordAlgOfBilinIsometry_realVec, map_neg, cliffordAlgOfBilinIsometry_realVec,
        cliffordGradingAlg_realVec]
  exact AlgEquiv.congr_fun heq x

/-- Property that a `ℂ`-algebra automorphism of `Cl(V, Q)` maps embedded real vectors `realVec Q V`
into `realVec Q V` (`GL_•(V)`). -/
@[expose] def IsVectorPreservingAut (Q : QuadraticForm ℝ V)
    (Φ : CliffordAlgebra (Q.baseChange ℂ) ≃ₐ[ℂ] CliffordAlgebra (Q.baseChange ℂ)) : Prop :=
  ∀ v : V, ∃ w : V, Φ (realVec Q v) = realVec Q w

/-- Definitional characterization of `IsVectorPreservingAut`. -/
theorem isVectorPreservingAut_iff (Q : QuadraticForm ℝ V)
    (Φ : CliffordAlgebra (Q.baseChange ℂ) ≃ₐ[ℂ] CliffordAlgebra (Q.baseChange ℂ)) :
    IsVectorPreservingAut Q Φ ↔ ∀ v : V, ∃ w : V, Φ (realVec Q v) = realVec Q w :=
  Iff.rfl

/-- Every vector-preserving Clifford algebra automorphism `Φ` (`GL_•(V)`) induces a `g`-isometry
on `V` (`GL_•(V) = O_•(V, g)`, `L926`). -/
theorem isVectorPreservingAut_isometry {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    {Φ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ]
      CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)}
    (hΦ : IsVectorPreservingAut (bilinQuadForm g) Φ) (u v : V) :
    let u' := (hΦ u).choose
    let v' := (hΦ v).choose
    g u' v' = g u v := by
  intro u' v'
  have hu' : Φ (realVec (bilinQuadForm g) u) = realVec (bilinQuadForm g) u' :=
    (hΦ u).choose_spec
  have hv' : Φ (realVec (bilinQuadForm g) v) = realVec (bilinQuadForm g) v' :=
    (hΦ v).choose_spec
  have hrel := congrArg Φ (realVec_mul_add_mul_realVec hg u v)
  rw [map_add, map_mul, map_mul, hu', hv', realVec_mul_add_mul_realVec hg u' v',
    map_smul, map_one] at hrel
  have hinj : Function.Injective (fun c : ℂ ↦
      c • (1 : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ))) := by
    intro c₁ c₂ h12
    have h1 : algebraMap ℂ (CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) c₁ =
        algebraMap ℂ (CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) c₂ := by
      simpa only [Algebra.algebraMap_eq_smul_one] using h12
    exact (RingHom.injective (algebraMap ℂ _)) h1
  have hsc := hinj hrel
  have hr : 2 * g u' v' = 2 * g u v := by
    have hre := congrArg Complex.re hsc
    simpa only [Complex.ofReal_re] using hre
  linarith

private theorem conjTranspose_mul_self_of_mem_unitaryGroup {N : Type*} [Fintype N] [DecidableEq N]
    {U : Matrix N N ℂ} (hU : U ∈ Matrix.unitaryGroup N ℂ) : Matrix.conjTranspose U * U = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU

private theorem mul_conjTranspose_self_of_mem_unitaryGroup {N : Type*} [Fintype N] [DecidableEq N]
    {U : Matrix N N ℂ} (hU : U ∈ Matrix.unitaryGroup N ℂ) : U * Matrix.conjTranspose U = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU

private theorem exists_exp_angle_of_smul_one_mem_unitaryGroup' {N : Type*} [Fintype N]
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

/-- Every unitary matrix `K` implementing the involutive twist `ρ` satisfies
`K = exp(i θ) • K†` (`L1082`, `L1250`). -/
theorem unitary_twist_eq_exp_mul_conjTranspose {d : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    [Nonempty N] {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    (e : Module.Basis (Fin (2 * d)) ℝ V) {sig : Fin (2 * d) → ℝ}
    (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin (2 * d), g (e a) (e b) = if a = b then sig a else 0)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    {K : Matrix N N ℂ} (hK : K ∈ Matrix.unitaryGroup N ℂ)
    (hKimpl : ∀ x : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ),
      Ψ (cliffordTwistAlg e hsig he x) = K * Ψ x * Matrix.conjTranspose K) :
    ∃ θ : ℝ, K = Complex.exp ((θ : ℂ) * Complex.I) • Matrix.conjTranspose K := by
  have hK2_unit : K * K ∈ Matrix.unitaryGroup N ℂ := Submonoid.mul_mem _ hK hK
  have hcomm : ∀ v : V, (K * K) * Ψ (realVec (bilinQuadForm g) v) =
      Ψ (realVec (bilinQuadForm g) v) * (K * K) := fun v ↦ by
    have h2 := congrArg Ψ (cliffordTwistAlg_involutive e hsig he (realVec (bilinQuadForm g) v))
    rw [hKimpl, hKimpl] at h2
    have hlhs : K * (K * Ψ (realVec (bilinQuadForm g) v) * Matrix.conjTranspose K) *
        Matrix.conjTranspose K =
        (K * K) * Ψ (realVec (bilinQuadForm g) v) * Matrix.conjTranspose (K * K) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hlhs] at h2
    calc (K * K) * Ψ (realVec (bilinQuadForm g) v)
        = ((K * K) * Ψ (realVec (bilinQuadForm g) v) * Matrix.conjTranspose (K * K)) *
            (K * K) := by
          simp only [Matrix.mul_assoc, conjTranspose_mul_self_of_mem_unitaryGroup hK2_unit,
            Matrix.mul_one]
      _ = Ψ (realVec (bilinQuadForm g) v) * (K * K) := by rw [h2]
  have hmem : Ψ.symm (K * K) ∈ cliffordCommutant (bilinQuadForm g) := by
    rw [mem_cliffordCommutant_iff]
    intro v
    apply Ψ.injective
    rw [map_mul Ψ, map_mul Ψ, Ψ.apply_symm_apply, (hcomm v).symm]
  obtain ⟨α, hα⟩ := (mem_cliffordCommutant_iff_exists_smul_one hg e hsig he).mp hmem
  have hαM : K * K = α • 1 := by
    have h := congrArg Ψ hα
    rwa [Ψ.apply_symm_apply, map_smul, map_one] at h
  obtain ⟨θ, rfl⟩ := exists_exp_angle_of_smul_one_mem_unitaryGroup' hK2_unit hαM
  refine ⟨θ, ?_⟩
  calc K = (K * K) * Matrix.conjTranspose K := by
        rw [Matrix.mul_assoc, mul_conjTranspose_self_of_mem_unitaryGroup hK, Matrix.mul_one]
    _ = Complex.exp ((θ : ℂ) * Complex.I) • Matrix.conjTranspose K := by
        rw [hαM, Algebra.smul_mul_assoc, Matrix.one_mul]

/-- Proposition `\label{EqGh}` (`L1230–1251`): for any unit `x` whose inner automorphism preserves
`realVec (bilinQuadForm g) V`, `x⁻¹ = α ρ(x†)` for some nonzero real scalar `α : ℝ`. -/
theorem innerAutInv_eq_smul_twist_conjTranspose {m : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    [Nonempty N] {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    (e : Module.Basis (Fin (2 * m)) ℝ V) {sig : Fin (2 * m) → ℝ}
    (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin (2 * m), g (e a) (e b) = if a = b then sig a else 0)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hadj : IsSignedHermitianRep g e sig Ψ) {K : Matrix N N ℂ}
    (hK : K ∈ Matrix.unitaryGroup N ℂ)
    (hKimpl : ∀ y : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ),
      Ψ (cliffordTwistAlg e hsig he y) = K * Ψ y * Matrix.conjTranspose K)
    (x : (CliffordAlgebra ((bilinQuadForm g).baseChange ℂ))ˣ)
    (hpres : ∀ v : V, ∃ w : V,
      (x : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) *
          realVec (bilinQuadForm g) v *
          (↑(x⁻¹) : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) =
        realVec (bilinQuadForm g) w) :
    ∃ α : ℝ, α ≠ 0 ∧
      (↑(x⁻¹) : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) =
        (α : ℂ) • cliffordTwistAlg e hsig he (Ψ.symm (Matrix.conjTranspose (Ψ (x : _)))) ∧
      Ψ (↑(x⁻¹) : _) =
        (α : ℂ) • (K * Matrix.conjTranspose (Ψ (x : _)) * Matrix.conjTranspose K) := by
  obtain ⟨i₀⟩ := ‹Nonempty N›
  obtain ⟨θ, hKθ⟩ := unitary_twist_eq_exp_mul_conjTranspose hg e hsig he Ψ hK hKimpl
  let X : Matrix N N ℂ := Ψ (x : _)
  let Xinv : Matrix N N ℂ := Ψ (↑(x⁻¹) : _)
  have hXX : X * Xinv = 1 := by
    rw [← map_mul]; change Ψ ((x : _) * (↑(x⁻¹) : _)) = 1; simp
  have hXinvX : Xinv * X = 1 := by
    rw [← map_mul]; change Ψ ((↑(x⁻¹) : _) * (x : _)) = 1; simp
  have hK1 : Matrix.conjTranspose K * K = 1 := conjTranspose_mul_self_of_mem_unitaryGroup hK
  have hK2 : K * Matrix.conjTranspose K = 1 := mul_conjTranspose_self_of_mem_unitaryGroup hK
  let A : Matrix N N ℂ := Matrix.conjTranspose K * Matrix.conjTranspose X * K * X
  let Ainv : Matrix N N ℂ := Xinv * Matrix.conjTranspose K * Matrix.conjTranspose Xinv * K
  have hAA : A * Ainv = 1 := by
    have hXadj : Matrix.conjTranspose X * Matrix.conjTranspose Xinv = 1 := by
      rw [← Matrix.conjTranspose_mul, hXinvX, Matrix.conjTranspose_one]
    calc A * Ainv
        = Matrix.conjTranspose K * Matrix.conjTranspose X * K * (X * Xinv) *
            Matrix.conjTranspose K * Matrix.conjTranspose Xinv * K := by
          simp only [A, Ainv, Matrix.mul_assoc]
      _ = Matrix.conjTranspose K * Matrix.conjTranspose X * (K * Matrix.conjTranspose K) *
            Matrix.conjTranspose Xinv * K := by
          rw [hXX, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Matrix.conjTranspose K * (Matrix.conjTranspose X * Matrix.conjTranspose Xinv) * K := by
          rw [hK2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hXadj, Matrix.mul_one, hK1]
  have hcomm : ∀ v : V, A * Ψ (realVec (bilinQuadForm g) v) =
      Ψ (realVec (bilinQuadForm g) v) * A := fun v ↦ by
    obtain ⟨w, hw⟩ := hpres v
    have h1 := congrArg (fun y ↦ Matrix.conjTranspose (Ψ y)) hw
    have h2 := congrArg (fun y ↦ Ψ (cliffordTwistAlg e hsig he y)) hw
    rw [← cliffordTwistAlg_realVec_eq_conjTranspose e hsig he Ψ hadj w,
      ← h2, hKimpl] at h1
    simp only [map_mul Ψ, Matrix.conjTranspose_mul, ← Matrix.mul_assoc] at h1
    have h1' : Matrix.conjTranspose Xinv * Matrix.conjTranspose (Ψ (realVec (bilinQuadForm g) v)) *
        Matrix.conjTranspose X =
      K * (X * Ψ (realVec (bilinQuadForm g) v) * Xinv) * Matrix.conjTranspose K := by
      simpa only [X, Xinv, Matrix.mul_assoc] using h1
    rw [← cliffordTwistAlg_realVec_eq_conjTranspose e hsig he Ψ hadj v, hKimpl] at h1'
    have h3 := congrArg (fun M : Matrix N N ℂ ↦ (Xinv * Matrix.conjTranspose K) * M * (K * X)) h1'
    have hlhs : (Xinv * Matrix.conjTranspose K) * (Matrix.conjTranspose Xinv *
        (K * Ψ (realVec (bilinQuadForm g) v) * Matrix.conjTranspose K) *
          Matrix.conjTranspose X) * (K * X) =
        Ainv * Ψ (realVec (bilinQuadForm g) v) * A := by
      simp only [A, Ainv, Matrix.mul_assoc]
    have hrhs : (Xinv * Matrix.conjTranspose K) *
        (K * (X * Ψ (realVec (bilinQuadForm g) v) * Xinv) * Matrix.conjTranspose K) *
          (K * X) = Ψ (realVec (bilinQuadForm g) v) := by
      calc (Xinv * Matrix.conjTranspose K) *
            (K * (X * Ψ (realVec (bilinQuadForm g) v) * Xinv) * Matrix.conjTranspose K) *
              (K * X)
          = Xinv * (Matrix.conjTranspose K * K) * X * Ψ (realVec (bilinQuadForm g) v) *
              Xinv * (Matrix.conjTranspose K * K) * X := by simp only [Matrix.mul_assoc]
        _ = (Xinv * X) * Ψ (realVec (bilinQuadForm g) v) * (Xinv * X) := by
            rw [hK1, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Ψ (realVec (bilinQuadForm g) v) := by rw [hXinvX, Matrix.one_mul, Matrix.mul_one]
    rw [hlhs, hrhs] at h3
    calc A * Ψ (realVec (bilinQuadForm g) v)
        = A * (Ainv * Ψ (realVec (bilinQuadForm g) v) * A) := by rw [h3]
      _ = (A * Ainv) * Ψ (realVec (bilinQuadForm g) v) * A := by simp only [Matrix.mul_assoc]
      _ = Ψ (realVec (bilinQuadForm g) v) * A := by rw [hAA, Matrix.one_mul]
  have hmem : Ψ.symm A ∈ cliffordCommutant (bilinQuadForm g) := by
    rw [mem_cliffordCommutant_iff]
    intro v
    apply Ψ.injective
    rw [map_mul Ψ, map_mul Ψ, Ψ.apply_symm_apply, (hcomm v).symm]
  obtain ⟨β, hβ⟩ := (mem_cliffordCommutant_iff_exists_smul_one hg e hsig he).mp hmem
  have hβM : A = β • 1 := by
    have h := congrArg Ψ hβ
    rwa [Ψ.apply_symm_apply, map_smul, map_one] at h
  have hβ_ne : β ≠ 0 := fun h0 ↦ by
    have hA0 : A = 0 := by rw [hβM, h0, zero_smul]
    have h10 := hAA
    rw [hA0, Matrix.zero_mul] at h10
    have h01 := congrArg (fun M : Matrix N N ℂ ↦ M i₀ i₀) h10
    simp at h01
  have hXKHX : Matrix.conjTranspose X * K * X = β • K := by
    calc Matrix.conjTranspose X * K * X
        = K * (Matrix.conjTranspose K * Matrix.conjTranspose X * K * X) := by
          simp only [← Matrix.mul_assoc, hK2, Matrix.one_mul]
      _ = β • K := by change K * A = _; rw [hβM, Algebra.mul_smul_comm, Matrix.mul_one]
  have hXKHX_adj := congrArg Matrix.conjTranspose hXKHX
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_smul] at hXKHX_adj
  have hXKHX_adj' : Matrix.conjTranspose X * Matrix.conjTranspose K * X =
      star β • Matrix.conjTranspose K := by
    simpa only [Matrix.mul_assoc] using hXKHX_adj
  have hβ_real_eq : β • K = star β • K := by
    calc β • K = Matrix.conjTranspose X * K * X := hXKHX.symm
      _ = Matrix.conjTranspose X * (Complex.exp ((θ : ℂ) * Complex.I) •
            Matrix.conjTranspose K) * X := by rw [← hKθ]
      _ = Complex.exp ((θ : ℂ) * Complex.I) •
            (Matrix.conjTranspose X * Matrix.conjTranspose K * X) := by
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      _ = Complex.exp ((θ : ℂ) * Complex.I) • (star β • Matrix.conjTranspose K) := by
          rw [hXKHX_adj']
      _ = star β • K := by
          rw [smul_smul, mul_comm _ (star β), ← smul_smul, ← hKθ]
  have hβ_star : starRingEnd ℂ β = β := by
    have hsub : (β - star β) • K = 0 := by rw [sub_smul, hβ_real_eq, sub_self]
    have h1 : (β - star β) • (1 : Matrix N N ℂ) = 0 := by
      have h' := congrArg (fun M : Matrix N N ℂ ↦ M * Matrix.conjTranspose K) hsub
      rwa [Algebra.smul_mul_assoc, Matrix.zero_mul, hK2] at h'
    have h00 := congrArg (fun M : Matrix N N ℂ ↦ M i₀ i₀) h1
    simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one,
      Matrix.zero_apply, sub_eq_zero] at h00
    exact h00.symm
  have hβ_ofReal : (β.re : ℂ) = β := Complex.conj_eq_iff_re.mp hβ_star
  let α : ℝ := (β.re)⁻¹
  have hβre_ne : β.re ≠ 0 := fun h0 ↦ hβ_ne (by rw [← hβ_ofReal, h0, Complex.ofReal_zero])
  have hα_ne : α ≠ 0 := inv_ne_zero hβre_ne
  have hconj_swap : Matrix.conjTranspose K * Matrix.conjTranspose X * K =
      K * Matrix.conjTranspose X * Matrix.conjTranspose K := by
    have hKt : Matrix.conjTranspose K =
        star (Complex.exp ((θ : ℂ) * Complex.I)) • K := by
      conv_lhs => rw [hKθ, Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose]
    have hunit : star (Complex.exp ((θ : ℂ) * Complex.I)) *
        Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        mul_neg, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    conv_lhs => rw [hKt]; rhs; rw [hKθ]
    rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      hunit, one_smul]
  have hXinv_mat : Xinv = (α : ℂ) • (K * Matrix.conjTranspose X * Matrix.conjTranspose K) := by
    have h1 : (α : ℂ) • A = 1 := by
      rw [hβM, smul_smul, ← hβ_ofReal, ← Complex.ofReal_mul, inv_mul_cancel₀ hβre_ne,
        Complex.ofReal_one, one_smul]
    calc Xinv = ((α : ℂ) • A) * Xinv := by rw [h1, Matrix.one_mul]
      _ = (α : ℂ) • (Matrix.conjTranspose K * Matrix.conjTranspose X * K * (X * Xinv)) := by
          simp only [A, Algebra.smul_mul_assoc, Matrix.mul_assoc]
      _ = (α : ℂ) • (K * Matrix.conjTranspose X * Matrix.conjTranspose K) := by
          rw [hXX, Matrix.mul_one, hconj_swap]
  refine ⟨α, hα_ne, ?_, hXinv_mat⟩
  apply Ψ.injective
  rw [map_smul, hKimpl, Ψ.apply_symm_apply]
  exact hXinv_mat

end GLInvarianceAndGh

/-! ### 2. Invertible Vectors, `P(V, g)`, Twisted Adjoint, `Pin(V, g)` and TauCeti Bridge -/

section PinAndPGroup

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Characterization of `V^× = {v ∈ V | g(v, v) ≠ 0}` as embedded invertible real vectors in
`Cl(V, g)`. -/
theorem isUnit_realVec_iff (g : LinearMap.BilinForm ℝ V) (v : V) :
    IsUnit (realVec (bilinQuadForm g) v) ↔ g v v ≠ 0 := by
  have : Invertible (2 : ℂ) := ⟨2⁻¹, by norm_num, by norm_num⟩
  rw [realVec_apply, CliffordAlgebra.isUnit_ι_iff, QuadraticForm.baseChange_one_tmul,
    bilinQuadForm_apply, Complex.coe_algebraMap, isUnit_iff_ne_zero, ne_eq,
    Complex.ofReal_eq_zero]

/-- Characterization of real Clifford-vector invertibility over `ℝ`:
`IsUnit (ι (bilinQuadForm g) v) ↔ g v v ≠ 0`. -/
theorem isUnit_clifford_ι_iff (g : LinearMap.BilinForm ℝ V) (v : V) :
    IsUnit (CliffordAlgebra.ι (bilinQuadForm g) v) ↔ g v v ≠ 0 := by
  have : Invertible (2 : ℝ) := ⟨2⁻¹, by norm_num, by norm_num⟩
  rw [CliffordAlgebra.isUnit_ι_iff, bilinQuadForm_apply, isUnit_iff_ne_zero]

/-- Unit in `Cl(V, g)` attached to a non-isotropic vector `v : V` (`g v v ≠ 0`). -/
@[expose] def unitRealVec (g : LinearMap.BilinForm ℝ V) (v : V) (hv : g v v ≠ 0) :
    (CliffordAlgebra ((bilinQuadForm g).baseChange ℂ))ˣ where
  val := realVec (bilinQuadForm g) v
  inv := (((g v v)⁻¹ : ℝ) : ℂ) • realVec (bilinQuadForm g) v
  val_inv := by
    rw [Algebra.mul_smul_comm, realVec_sq, smul_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hv, Complex.ofReal_one, one_smul]
  inv_val := by
    rw [Algebra.smul_mul_assoc, realVec_sq, smul_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hv, Complex.ofReal_one, one_smul]

@[simp] theorem coe_unitRealVec (g : LinearMap.BilinForm ℝ V) (v : V) (hv : g v v ≠ 0) :
    ((unitRealVec g v hv : (CliffordAlgebra ((bilinQuadForm g).baseChange ℂ))ˣ) :
      CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) = realVec (bilinQuadForm g) v := rfl

@[simp] theorem coe_inv_unitRealVec (g : LinearMap.BilinForm ℝ V) (v : V) (hv : g v v ≠ 0) :
    ((((unitRealVec g v hv)⁻¹ : (CliffordAlgebra ((bilinQuadForm g).baseChange ℂ))ˣ) :
      CliffordAlgebra ((bilinQuadForm g).baseChange ℂ))) =
      (((g v v)⁻¹ : ℝ) : ℂ) • realVec (bilinQuadForm g) v := rfl

/-- The group `P(V, g) ⊂ Cl(V, g)^×` generated by invertible real vectors `V^×`. -/
@[expose] def cliffordPGroup (g : LinearMap.BilinForm ℝ V) :
    Subgroup (CliffordAlgebra ((bilinQuadForm g).baseChange ℂ))ˣ :=
  Subgroup.closure {u | ∃ v : V, g v v ≠ 0 ∧ (u : _) = realVec (bilinQuadForm g) v}

theorem unitRealVec_mem_cliffordPGroup {g : LinearMap.BilinForm ℝ V} (v : V) (hv : g v v ≠ 0) :
    unitRealVec g v hv ∈ cliffordPGroup g :=
  Subgroup.subset_closure ⟨v, hv, rfl⟩

/-- Negative-signature factor count `q(v₁ ⋯ v_k) = #{i | g(v_i, v_i) < 0}` on a vector list. -/
@[expose] def negNormCount (g : LinearMap.BilinForm ℝ V) (l : List V) : ℕ :=
  (l.filter fun v ↦ decide (g v v < 0)).length

theorem negNormCount_nil (g : LinearMap.BilinForm ℝ V) : negNormCount g [] = 0 := rfl

theorem negNormCount_cons (g : LinearMap.BilinForm ℝ V) (v : V) (l : List V) :
    negNormCount g (v :: l) = (if g v v < 0 then 1 else 0) + negNormCount g l := by
  dsimp only [negNormCount]
  by_cases hv : g v v < 0 <;> simp [hv, Nat.add_comm]

theorem negNormCount_append (g : LinearMap.BilinForm ℝ V) (l₁ l₂ : List V) :
    negNormCount g (l₁ ++ l₂) = negNormCount g l₁ + negNormCount g l₂ := by
  simp [negNormCount, List.filter_append]

@[simp] theorem negNormCount_reverse (g : LinearMap.BilinForm ℝ V) (l : List V) :
    negNormCount g l.reverse = negNormCount g l := by
  simp [negNormCount, List.filter_reverse]

/-- Clifford product unit attached to a list of invertible vectors `v₁, …, v_k ∈ V^×`. -/
def unitProdOfList (g : LinearMap.BilinForm ℝ V) (l : List V) (hl : ∀ v ∈ l, g v v ≠ 0) :
    (CliffordAlgebra ((bilinQuadForm g).baseChange ℂ))ˣ :=
  (l.attach.map fun v ↦ unitRealVec g v.1 (hl v.1 v.2)).prod

@[simp] theorem coe_unitProdOfList (g : LinearMap.BilinForm ℝ V) (l : List V)
    (hl : ∀ v ∈ l, g v v ≠ 0) :
    ((unitProdOfList g l hl : (CliffordAlgebra ((bilinQuadForm g).baseChange ℂ))ˣ) :
      CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) =
      (l.map (realVec (bilinQuadForm g))).prod := by
  induction l with
  | nil => simp [unitProdOfList]
  | cons v l ih =>
    have hl' : ∀ w ∈ l, g w w ≠ 0 := fun w hw ↦ hl w (List.mem_cons_of_mem v hw)
    rw [unitProdOfList]
    simp only [List.attach_cons, List.map_cons, List.prod_cons, Units.val_mul, coe_unitRealVec]
    congr 1
    simpa only [unitProdOfList, List.map_map, Function.comp_def] using ih hl'

theorem unitProdOfList_mem_cliffordPGroup (g : LinearMap.BilinForm ℝ V) (l : List V)
    (hl : ∀ v ∈ l, g v v ≠ 0) : unitProdOfList g l hl ∈ cliffordPGroup g := by
  dsimp only [unitProdOfList]
  refine Subgroup.list_prod_mem _ fun u hu ↦ ?_
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
  exact unitRealVec_mem_cliffordPGroup v.1 (hl v.1 v.2)

@[simp] theorem coe_inv_unitProdOfList (g : LinearMap.BilinForm ℝ V) (l : List V)
    (hl : ∀ v ∈ l, g v v ≠ 0) :
    (((unitProdOfList g l hl)⁻¹ : (CliffordAlgebra ((bilinQuadForm g).baseChange ℂ))ˣ) :
      CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) =
      ((l.map fun v ↦ (g v v)⁻¹).prod : ℂ) •
        (l.reverse.map (realVec (bilinQuadForm g))).prod := by
  induction l with
  | nil => simp [unitProdOfList]
  | cons v l ih =>
    have hl' : ∀ w ∈ l, g w w ≠ 0 := fun w hw ↦ hl w (List.mem_cons_of_mem v hw)
    have hunit : unitProdOfList g (v :: l) hl =
        unitRealVec g v (hl v (List.mem_cons_self ..)) * unitProdOfList g l hl' := by
      apply Units.ext
      simp only [Units.val_mul, coe_unitProdOfList, coe_unitRealVec, List.map_cons, List.prod_cons]
    rw [hunit, _root_.mul_inv_rev, Units.val_mul, ih hl', coe_inv_unitRealVec]
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, Complex.ofReal_mul,
      mul_comm (((g v v)⁻¹ : ℝ) : ℂ)]

/-- Relation `\label{EqRelInt}` (`L1264–1271`): for any product `x = v₁ ⋯ v_k ∈ P(V, g)`,
`x⁻¹ = (∏ g(v_i, v_i)⁻¹) • ρ(x†)`. -/
theorem prod_unitRealVec_inv_eq {d : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    {g : LinearMap.BilinForm ℝ V} (e : Module.Basis (Fin d) ℝ V) {sig : Fin d → ℝ}
    (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hadj : IsSignedHermitianRep g e sig Ψ) (l : List V) (hl : ∀ v ∈ l, g v v ≠ 0) :
    let u := unitProdOfList g l hl
    ((↑(u⁻¹) : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ))) =
      ((l.map fun v ↦ (g v v)⁻¹).prod : ℂ) •
        cliffordTwistAlg e hsig he (Ψ.symm (Matrix.conjTranspose (Ψ (u : _)))) := by
  intro u
  have hrev : cliffordTwistAlg e hsig he (Ψ.symm (Matrix.conjTranspose (Ψ (u : _)))) =
      (l.reverse.map (realVec (bilinQuadForm g))).prod := by
    dsimp only [u]
    rw [coe_unitProdOfList]
    clear u
    induction l with
    | nil => simp
    | cons v l ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, Matrix.conjTranspose_mul,
        List.reverse_cons, List.map_append, List.map_nil, List.prod_append, List.prod_nil,
        mul_one]
      have hv : cliffordTwistAlg e hsig he
          (Ψ.symm (Matrix.conjTranspose (Ψ (realVec (bilinQuadForm g) v)))) =
          realVec (bilinQuadForm g) v := by
        rw [← cliffordTwistAlg_realVec_eq_conjTranspose e hsig he Ψ hadj v,
          Ψ.symm_apply_apply, cliffordTwistAlg_involutive]
      rw [ih (fun w hw ↦ hl w (List.mem_cons_of_mem v hw)), hv]
  rw [hrev]
  exact coe_inv_unitProdOfList g l hl

/-- Twisted adjoint action `tad_x(y) := χ(x) y x⁻¹` (`L1273`). -/
@[expose] def twistedAdjointAct {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {Q : QuadraticForm R M} (x : (CliffordAlgebra Q)ˣ) (y : CliffordAlgebra Q) :
    CliffordAlgebra Q :=
  CliffordAlgebra.involute (x : CliffordAlgebra Q) * y * (↑(x⁻¹) : CliffordAlgebra Q)

/-- Definitional unfolding of `twistedAdjointAct`. -/
theorem twistedAdjointAct_def {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {Q : QuadraticForm R M} (x : (CliffordAlgebra Q)ˣ) (y : CliffordAlgebra Q) :
    twistedAdjointAct x y =
      CliffordAlgebra.involute (x : CliffordAlgebra Q) * y * (↑(x⁻¹) : CliffordAlgebra Q) := rfl

@[simp] theorem twistedAdjointAct_one {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {Q : QuadraticForm R M} (y : CliffordAlgebra Q) :
    twistedAdjointAct (1 : (CliffordAlgebra Q)ˣ) y = y := by
  simp [twistedAdjointAct_def]

theorem twistedAdjointAct_mul {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {Q : QuadraticForm R M} (x₁ x₂ : (CliffordAlgebra Q)ˣ) (y : CliffordAlgebra Q) :
    twistedAdjointAct (x₁ * x₂) y = twistedAdjointAct x₁ (twistedAdjointAct x₂ y) := by
  simp only [twistedAdjointAct_def, Units.val_mul, map_mul, _root_.mul_inv_rev, mul_assoc]

/-- Twisted adjoint action of a non-isotropic vector `v ∈ V^×` is the hyperplane reflection
`u ↦ u - (2 g(v, u) / g(v, v)) • v`, and equals `-ad_v(u)` (`L1275`, `L1281`). -/
theorem twistedAdjointAct_unitRealVec {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm) (v u : V)
    (hv : g v v ≠ 0) :
    twistedAdjointAct (unitRealVec g v hv) (realVec (bilinQuadForm g) u) =
        realVec (bilinQuadForm g) (u - (2 * g v u / g v v) • v) ∧
      twistedAdjointAct (unitRealVec g v hv) (realVec (bilinQuadForm g) u) =
        -((unitRealVec g v hv : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) *
          realVec (bilinQuadForm g) u *
          (↑((unitRealVec g v hv)⁻¹) : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ))) := by
  rw [twistedAdjointAct_def, coe_unitRealVec, coe_inv_unitRealVec, realVec_apply,
    CliffordAlgebra.involute_ι, ← realVec_apply]
  have hneg : (-realVec (bilinQuadForm g) v) * realVec (bilinQuadForm g) u *
      ((((g v v)⁻¹ : ℝ) : ℂ) • realVec (bilinQuadForm g) v) =
      -(realVec (bilinQuadForm g) v * realVec (bilinQuadForm g) u *
        ((((g v v)⁻¹ : ℝ) : ℂ) • realVec (bilinQuadForm g) v)) := by
    rw [neg_mul, neg_mul]
  refine ⟨?_, hneg⟩
  rw [hneg, mul_smul_comm]
  have hcomm : realVec (bilinQuadForm g) v * realVec (bilinQuadForm g) u =
      ((2 * g v u : ℝ) : ℂ) • (1 : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) -
        realVec (bilinQuadForm g) u * realVec (bilinQuadForm g) v :=
    eq_sub_of_add_eq (realVec_mul_add_mul_realVec hg v u)
  rw [hcomm, sub_mul, Algebra.smul_mul_assoc, one_mul, mul_assoc, realVec_sq,
    Algebra.mul_smul_comm, mul_one, smul_sub, neg_sub, smul_smul,
    ← Complex.ofReal_mul, inv_mul_cancel₀ hv, Complex.ofReal_one, one_smul, smul_smul,
    ← Complex.ofReal_mul, map_sub, realVec_smul_eq_complex_smul]
  congr 1
  congr 1
  rw [div_eq_mul_inv, mul_comm (2 * g v u)]

/-- The unit sphere `S = {v ∈ V | g(v, v) = ±1}` (`L1286`). -/
@[expose] def cliffordUnitSphere (g : LinearMap.BilinForm ℝ V) : Set V :=
  {v : V | g v v = 1 ∨ g v v = -1}

@[simp] theorem mem_cliffordUnitSphere_iff (g : LinearMap.BilinForm ℝ V) (v : V) :
    v ∈ cliffordUnitSphere g ↔ g v v = 1 ∨ g v v = -1 := Iff.rfl

theorem ne_zero_of_mem_cliffordUnitSphere {g : LinearMap.BilinForm ℝ V} {v : V}
    (hv : v ∈ cliffordUnitSphere g) : g v v ≠ 0 := by
  rcases hv with h | h <;> rw [h] <;> norm_num

/-- Orthogonal reflection behavior of `tad_v` on `v ∈ S`: `tad_v(u) = u` for `g(v, u) = 0` and
`tad_v(v) = -v` (`L1290`). -/
theorem twistedAdjointAct_unitSphere_apply {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    {v : V} (hv : v ∈ cliffordUnitSphere g) :
    let hnz := ne_zero_of_mem_cliffordUnitSphere hv
    (∀ u : V, g v u = 0 →
      twistedAdjointAct (unitRealVec g v hnz) (realVec (bilinQuadForm g) u) =
        realVec (bilinQuadForm g) u) ∧
      twistedAdjointAct (unitRealVec g v hnz) (realVec (bilinQuadForm g) v) =
        -realVec (bilinQuadForm g) v := by
  intro hnz
  refine ⟨fun u hu ↦ ?_, ?_⟩
  · rw [(twistedAdjointAct_unitRealVec hg v u hnz).1, hu, mul_zero, zero_div, zero_smul, sub_zero]
  · rw [(twistedAdjointAct_unitRealVec hg v v hnz).1, mul_div_cancel_right₀ _ hnz,
      two_smul, sub_add_cancel_left, map_neg]

/-- The indefinite Pin group `Pin(V, g) ⊂ P(V, g)` generated by the unit sphere `S` (`EqPin`). -/
@[expose] def cliffordPinGroup (g : LinearMap.BilinForm ℝ V) :
    Subgroup (CliffordAlgebra ((bilinQuadForm g).baseChange ℂ))ˣ :=
  Subgroup.closure {u | ∃ v ∈ cliffordUnitSphere g, (u : _) = realVec (bilinQuadForm g) v}

theorem cliffordPinGroup_le_cliffordPGroup (g : LinearMap.BilinForm ℝ V) :
    cliffordPinGroup g ≤ cliffordPGroup g := by
  refine Subgroup.closure_mono fun u ⟨v, hv, huv⟩ ↦ ⟨v, ne_zero_of_mem_cliffordUnitSphere hv, huv⟩

/-- Every product of elements of the unit sphere `S` lies in `Pin(V, g)` and satisfies
`x⁻¹ = (-1)^{q(l)} ρ(x†)` (`L1304`). -/
theorem prod_unitSphere_inv_eq {d : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    {g : LinearMap.BilinForm ℝ V} (e : Module.Basis (Fin d) ℝ V) {sig : Fin d → ℝ}
    (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hadj : IsSignedHermitianRep g e sig Ψ) (l : List V)
    (hl : ∀ v ∈ l, v ∈ cliffordUnitSphere g) :
    let hnz := fun v hv ↦ ne_zero_of_mem_cliffordUnitSphere (hl v hv)
    let u := unitProdOfList g l hnz
    u ∈ cliffordPinGroup g ∧
      ((↑(u⁻¹) : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ))) =
        ((-1 : ℂ) ^ negNormCount g l) •
          cliffordTwistAlg e hsig he (Ψ.symm (Matrix.conjTranspose (Ψ (u : _)))) := by
  intro hnz u
  have hmem : u ∈ cliffordPinGroup g := by
    dsimp only [u, unitProdOfList]
    refine Subgroup.list_prod_mem _ fun y hy ↦ ?_
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
    exact Subgroup.subset_closure ⟨v.1, hl v.1 v.2, coe_unitRealVec _ _ _⟩
  have hprod : (l.map fun v ↦ (g v v)⁻¹).prod = (-1 : ℝ) ^ negNormCount g l := by
    clear u hmem hnz
    induction l with
    | nil => simp [negNormCount]
    | cons v l ih =>
      rw [List.map_cons, List.prod_cons, negNormCount_cons,
        ih (fun w hw ↦ hl w (List.mem_cons_of_mem v hw))]
      rcases hl v (List.mem_cons_self ..) with hv | hv
      · have hnot : ¬ ((1 : ℝ) < 0) := by norm_num
        simp [hv, hnot]
      · have hlt : (-1 : ℝ) < 0 := by norm_num
        simp [hv, hlt, pow_add, pow_one]
  refine ⟨hmem, ?_⟩
  have hrel := prod_unitRealVec_inv_eq e hsig he Ψ hadj l hnz
  dsimp only [u] at hrel ⊢
  rw [hrel, hprod]
  simp

/-- Quadratic form product along a list of unit-sphere vectors equals `(-1)^{q(l)}`. -/
theorem prod_unitSphere_map_quadForm {g : LinearMap.BilinForm ℝ V} (l : List V)
    (hl : ∀ v ∈ l, v ∈ cliffordUnitSphere g) :
    (l.map (bilinQuadForm g)).prod = (-1 : ℝ) ^ negNormCount g l := by
  induction l with
  | nil => simp [negNormCount]
  | cons v l ih =>
    rw [List.map_cons, List.prod_cons, negNormCount_cons,
      ih (fun w hw ↦ hl w (List.mem_cons_of_mem v hw))]
    rcases hl v (List.mem_cons_self ..) with hv | hv
    · have hnot : ¬ ((1 : ℝ) < 0) := by norm_num
      simp [bilinQuadForm_apply, hv, hnot]
    · have hlt : (-1 : ℝ) < 0 := by norm_num
      simp [bilinQuadForm_apply, hv, hlt, pow_add, pow_one]

/-- Bridge to TauCeti's `pinGroup` and `pinToOrthogonal`: every real vector of norm `-1` lies in
`CliffordAlgebra.pinGroup (bilinQuadForm g)` and acts on `V` via `pinToOrthogonal` by the
hyperplane reflection `m ↦ m + 2 g(v, m) v = m - (2 g(v, m) / g(v, v)) v`. -/
theorem realNegSphere_mem_pinGroup_and_action {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    {v : V} (hv : g v v = -1) (m : V) :
    CliffordAlgebra.ι (bilinQuadForm g) v ∈ pinGroup (bilinQuadForm g) ∧
      ((CliffordAlgebra.pinToOrthogonal (bilinQuadForm g)
        ⟨CliffordAlgebra.ι (bilinQuadForm g) v,
          CliffordAlgebra.ι_mem_pinGroup ((bilinQuadForm_apply g v).trans hv)⟩ :
          TauCeti.QuadraticMap.orthogonalGroup (bilinQuadForm g)) : V ≃ₗ[ℝ] V) m =
        m - (2 * g v m / g v v) • v := by
  refine ⟨CliffordAlgebra.ι_mem_pinGroup ((bilinQuadForm_apply g v).trans hv), ?_⟩
  rw [CliffordAlgebra.pinToOrthogonal_ι_apply (Q := bilinQuadForm g)
    ((bilinQuadForm_apply g v).trans hv) m]
  have hpol : QuadraticMap.polar (bilinQuadForm g) v m = 2 * g v m := by
    change g (v + m) (v + m) - g v v - g m m = 2 * g v m
    simp only [map_add, LinearMap.add_apply, hg.eq m v]
    ring
  rw [hpol, hv, div_neg, div_one, neg_smul, sub_neg_eq_add]

/-- Canonical bridge to TauCeti's `spinGroup`: for an even-length list `l` of unit-sphere vectors,
the real Clifford product `∏ ι(v_i)` lies in `CliffordAlgebra.spinGroup (bilinQuadForm g)` if and
only if its negative-signature count `negNormCount g l` is even. -/
theorem prod_unitSphere_mem_spinGroup_iff {g : LinearMap.BilinForm ℝ V} (l : List V)
    (hl : ∀ v ∈ l, v ∈ cliffordUnitSphere g) (heven : Even l.length) :
    (l.map (CliffordAlgebra.ι (bilinQuadForm g))).prod ∈ spinGroup (bilinQuadForm g) ↔
      Even (negNormCount g l) := by
  have hQ := prod_unitSphere_map_quadForm l hl
  constructor
  · intro hspin
    have hnorm : star (l.map (CliffordAlgebra.ι (bilinQuadForm g))).prod *
        (l.map (CliffordAlgebra.ι (bilinQuadForm g))).prod =
        algebraMap ℝ (CliffordAlgebra (bilinQuadForm g)) ((-1 : ℝ) ^ negNormCount g l) := by
      rw [CliffordAlgebra.star_prod_map_ι_mul_prod_map_ι, heven.neg_one_pow, one_mul, hQ]
    have hstar : star (l.map (CliffordAlgebra.ι (bilinQuadForm g))).prod *
        (l.map (CliffordAlgebra.ι (bilinQuadForm g))).prod = 1 :=
      spinGroup.star_mul_self_of_mem hspin
    rw [hstar, ← map_one (algebraMap ℝ (CliffordAlgebra (bilinQuadForm g)))] at hnorm
    have hscalar := congrArg (CliffordAlgebra.scalarTrace (bilinQuadForm g)) hnorm
    rw [CliffordAlgebra.scalarTrace_algebraMap, CliffordAlgebra.scalarTrace_algebraMap] at hscalar
    by_contra hodd
    rw [(Nat.not_even_iff_odd.mp hodd).neg_one_pow] at hscalar
    norm_num at hscalar
  · intro hq
    refine CliffordAlgebra.prod_map_ι_mem_spinGroup heven ?_
    rw [hQ, hq.neg_one_pow]

end PinAndPGroup

end Papers.arxiv_2502_18105
