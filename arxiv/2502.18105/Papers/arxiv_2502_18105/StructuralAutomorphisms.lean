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

public import Papers.arxiv_2502_18105.EvenCliffordAlgebra
public import Papers.arxiv_2502_18105.ChiralTwistAndKrein
public import Papers.arxiv_2502_18105.TwistedRealAndClifford

import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis

/-!
# Structural Automorphisms of Even-Dimensional Clifford Algebras and Regularity

Formalization of the three structural automorphisms of `Cl(V, g)` and their properties in Section
3.2 of Gaston Nieuviarts, *Emergence of Lorentz symmetry from an almost-commutative twisted
spectral triple* (`arXiv:2502.18105v3`), under standard Lean axioms:

1. Isometric lifting `cliffordAlgOfBilinIsometry` of real `g`-isometries to complexified Clifford
   algebra automorphisms, and star-transport criterion `star_transport_of_realVec`.
2. Twist `ρ` (`cliffordTwistAlg`), grading `χ` (`cliffordGradingAlg`), induced vector complex
   conjugation `vecConjOfRep`, and charge conjugation `κ` (`cliffordChargeAlg`), together with
   `κ(v) = χ(v̄)`, `ρ(v̄) = vᵀ = \overline{ρ(v)}`, and reflection properties on `(V, g)`.
3. Involutivity `ρ² = χ² = κ² = 1` (`propInvol`) and the induced `+1`/`-1` eigenspace direct-sum
   decompositions `Cl = Cl⁺ ⊕ Cl⁻` (`invol_eigenspace_decomp`, `isCompl_involSubmodules`,
   `structural_eigenspace_decomp`).
4. Pairwise commutation `ρ ∘ χ = χ ∘ ρ`, `ρ ∘ κ = κ ∘ ρ`, `κ ∘ χ = χ ∘ κ` (`propComStructAutom`).
5. Star-preservation of `ρ`, `χ`, `κ` under unitary signed-Hermitian representations and
   `B(H)`-regularity of `ρ` (`propRegKK`).

## Main declarations

* `Papers.arxiv_2502_18105.IsConjInvariantRep`,
  `Papers.arxiv_2502_18105.cliffordAlgOfBilinIsometry`,
  `Papers.arxiv_2502_18105.star_transport_of_realVec`
* `Papers.arxiv_2502_18105.twistVec`, `Papers.arxiv_2502_18105.cliffordTwistAlg`,
  `Papers.arxiv_2502_18105.cliffordGradingAlg`, `Papers.arxiv_2502_18105.vecConjOfRep`,
  `Papers.arxiv_2502_18105.cliffordChargeAlg`
* `Papers.arxiv_2502_18105.involPosSubmodule`, `Papers.arxiv_2502_18105.involNegSubmodule`,
  `Papers.arxiv_2502_18105.invol_eigenspace_decomp`,
  `Papers.arxiv_2502_18105.isCompl_involSubmodules`,
  `Papers.arxiv_2502_18105.propInvol`,
  `Papers.arxiv_2502_18105.structural_eigenspace_decomp`
* `Papers.arxiv_2502_18105.propComStructAutom`, `Papers.arxiv_2502_18105.propRegKK`,
  `Papers.arxiv_2502_18105.cliffordTwistAlg_conjTranspose`,
  `Papers.arxiv_2502_18105.cliffordGradingAlg_conjTranspose`,
  `Papers.arxiv_2502_18105.cliffordChargeAlg_conjTranspose`

## Source correspondence

* `Emergence_of_Lorentz_symmetry_from_an_almost-commutative_twisted_spectral_triple.tex`
  (`arXiv:2502.18105v3`), §3.2 (`\label{DefKCliff}`,
  `L1012–1017`).

## Formalization Notes

None for this module.
-/

public section

noncomputable section

open Complex
open scoped InnerProductSpace ComplexStarModule TensorProduct

namespace Papers.arxiv_2502_18105

/-! ### 1. Isometric Lifts and Structural Automorphisms -/

section StructuralDefs

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Property that entrywise matrix conjugation `matConj` preserves the image `Ψ(V)` of embedded
real vectors inside `Matrix N N ℂ`. -/
@[expose] def IsConjInvariantRep {N : Type*} [Fintype N] [DecidableEq N]
    (Q : QuadraticForm ℝ V) (Ψ : CliffordAlgebra (Q.baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ) : Prop :=
  ∀ v : V, ∃ w : V, matConj (Ψ (realVec Q v)) = Ψ (realVec Q w)

/-- Definitional unfolding of `IsConjInvariantRep`. -/
theorem isConjInvariantRep_def {N : Type*} [Fintype N] [DecidableEq N]
    (Q : QuadraticForm ℝ V) (Ψ : CliffordAlgebra (Q.baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ) :
    IsConjInvariantRep Q Ψ = (∀ v : V, ∃ w : V, matConj (Ψ (realVec Q v)) = Ψ (realVec Q w)) := rfl

@[simp] theorem isConjInvariantRep_iff {N : Type*} [Fintype N] [DecidableEq N]
    {Q : QuadraticForm ℝ V} {Ψ : CliffordAlgebra (Q.baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ} :
    IsConjInvariantRep Q Ψ ↔ ∀ v : V, ∃ w : V, matConj (Ψ (realVec Q v)) = Ψ (realVec Q w) :=
  Iff.rfl

/-- Lift a real `g`-isometry `R : V ≃ₗ[ℝ] V` to a `ℂ`-algebra automorphism of
`CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)`. -/
def cliffordAlgOfBilinIsometry {g : LinearMap.BilinForm ℝ V}
    (R : V ≃ₗ[ℝ] V) (hR : ∀ u v : V, g (R u) (R v) = g u v) :
    CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ]
      CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) :=
  let Rℂ := R.baseChange ℝ ℂ V V
  let iso : ((bilinQuadForm g).baseChange ℂ).IsometryEquiv ((bilinQuadForm g).baseChange ℂ) :=
    { toLinearEquiv := Rℂ
      map_app' x := by
        have hpol : ∀ u v : ℂ ⊗[ℝ] V,
            QuadraticMap.polar ((bilinQuadForm g).baseChange ℂ) (Rℂ u) (Rℂ v) =
              QuadraticMap.polar ((bilinQuadForm g).baseChange ℂ) u v := by
          intro u v
          induction u using TensorProduct.inductionOn with
          | tmul z₁ w₁ =>
            induction v using TensorProduct.inductionOn with
            | tmul z₂ w₂ =>
              simp only [Rℂ, LinearEquiv.baseChange_tmul, QuadraticForm.polar_baseChange_tmul]
              congr 1
              change g (R w₁ + R w₂) (R w₁ + R w₂) - g (R w₁) (R w₁) - g (R w₂) (R w₂) =
                g (w₁ + w₂) (w₁ + w₂) - g w₁ w₁ - g w₂ w₂
              rw [g.add_left, g.add_right, g.add_right, g.add_left, g.add_right, g.add_right,
                hR, hR, hR, hR]
            | add v₁ v₂ hv₁ hv₂ => simp only [map_add, QuadraticMap.polar_add_right, hv₁, hv₂]
          | add u₁ u₂ hu₁ hu₂ => simp only [map_add, QuadraticMap.polar_add_left, hu₁, hu₂]
        have h2 := hpol x x
        simp only [QuadraticMap.polar_self] at h2
        exact nsmul_right_injective (by norm_num : (2 : ℕ) ≠ 0) h2 }
  CliffordAlgebra.equivOfIsometry iso

@[simp] theorem cliffordAlgOfBilinIsometry_realVec {g : LinearMap.BilinForm ℝ V}
    (R : V ≃ₗ[ℝ] V) (hR : ∀ u v : V, g (R u) (R v) = g u v) (v : V) :
    cliffordAlgOfBilinIsometry R hR (realVec (bilinQuadForm g) v) =
      realVec (bilinQuadForm g) (R v) := by
  rw [realVec_apply, realVec_apply, cliffordAlgOfBilinIsometry,
    CliffordAlgebra.equivOfIsometry_apply, CliffordAlgebra.map_apply_ι]
  change CliffordAlgebra.ι _ (R.baseChange ℝ ℂ V V (1 ⊗ₜ[ℝ] v)) = _
  rw [LinearEquiv.baseChange_tmul]

/-- Transported star-preservation criterion on `Matrix N N ℂ` for an automorphism `α` of
`CliffordAlgebra (Q.baseChange ℂ)` determined on real vectors `realVec Q v`. -/
theorem star_transport_of_realVec {N : Type*} [Fintype N] [DecidableEq N]
    {Q : QuadraticForm ℝ V} (Ψ : CliffordAlgebra (Q.baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (α : CliffordAlgebra (Q.baseChange ℂ) ≃ₐ[ℂ] CliffordAlgebra (Q.baseChange ℂ))
    (hvec : ∀ v : V,
      Ψ (α (Ψ.symm (Matrix.conjTranspose (Ψ (realVec Q v))))) =
        Matrix.conjTranspose (Ψ (α (realVec Q v))))
    (M : Matrix N N ℂ) :
    Ψ (α (Ψ.symm (Matrix.conjTranspose M))) = Matrix.conjTranspose (Ψ (α (Ψ.symm M))) := by
  obtain ⟨x, rfl⟩ := Ψ.surjective M
  rw [Ψ.symm_apply_apply]
  induction x using CliffordAlgebra.induction with
  | algebraMap z => simp [Algebra.algebraMap_eq_smul_one, Matrix.conjTranspose_smul]
  | ι w =>
    induction w using TensorProduct.inductionOn with
    | tmul z v =>
      have hz : z ⊗ₜ[ℝ] v = z • ((1 : ℂ) ⊗ₜ[ℝ] v) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hz, map_smul, map_smul, Matrix.conjTranspose_smul, map_smul, map_smul, map_smul,
        ← realVec_apply, hvec v, map_smul, map_smul, Matrix.conjTranspose_smul]
    | add w₁ w₂ h₁ h₂ => simp only [map_add, Matrix.conjTranspose_add] at h₁ h₂ ⊢; rw [h₁, h₂]
  | add x y hx hy => simp only [map_add, Matrix.conjTranspose_add] at hx hy ⊢; rw [hx, hy]
  | mul x y hx hy => simp only [map_mul, Matrix.conjTranspose_mul] at hx hy ⊢; rw [hx, hy]

/-- Vector reflection `e_a ↦ sig a • e_a` associated to a real basis `e` and causal sign vector
`sig`. -/
def twistVec {d : ℕ} (e : Module.Basis (Fin d) ℝ V) {sig : Fin d → ℝ}
    (hsig : PseudoEuclidean.IsCausalSignVec sig) : V ≃ₗ[ℝ] V :=
  e.equiv (e.isUnitSMul fun a ↦ (hsig.ne_zero a).isUnit) (Equiv.refl _)

/-- Definitional unfolding of `twistVec`. -/
theorem twistVec_def {d : ℕ} (e : Module.Basis (Fin d) ℝ V) {sig : Fin d → ℝ}
    (hsig : PseudoEuclidean.IsCausalSignVec sig) :
    twistVec e hsig = e.equiv (e.isUnitSMul fun a ↦ (hsig.ne_zero a).isUnit) (Equiv.refl _) := by
  rfl

@[simp] theorem twistVec_basis {d : ℕ} (e : Module.Basis (Fin d) ℝ V)
    {sig : Fin d → ℝ} (hsig : PseudoEuclidean.IsCausalSignVec sig) (a : Fin d) :
    twistVec e hsig (e a) = sig a • e a := by
  simp [twistVec, Module.Basis.equiv_apply, Module.Basis.isUnitSMul_apply]

/-- Coordinate representation of `twistVec e hsig v` in the basis `e`. -/
theorem twistVec_repr {d : ℕ} (e : Module.Basis (Fin d) ℝ V)
    {sig : Fin d → ℝ} (hsig : PseudoEuclidean.IsCausalSignVec sig) (v : V) (b : Fin d) :
    e.repr (twistVec e hsig v) b = sig b * e.repr v b := by
  have hv : v = ∑ a : Fin d, e.repr v a • e a := (e.sum_repr v).symm
  conv_lhs => rw [hv]
  rw [map_sum]
  simp [twistVec_basis, mul_comm, Finsupp.single_apply]

@[simp] theorem twistVec_involutive {d : ℕ} (e : Module.Basis (Fin d) ℝ V)
    {sig : Fin d → ℝ} (hsig : PseudoEuclidean.IsCausalSignVec sig) (v : V) :
    twistVec e hsig (twistVec e hsig v) = v := by
  refine e.ext_elem fun b ↦ ?_
  rw [twistVec_repr, twistVec_repr, ← mul_assoc, hsig.mul_self b, one_mul]

/-- The vector reflection `twistVec e hsig` preserves the bilinear form `g`. -/
theorem twistVec_isometry {d : ℕ}
    {g : LinearMap.BilinForm ℝ V} (e : Module.Basis (Fin d) ℝ V)
    {sig : Fin d → ℝ} (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0) (u v : V) :
    g (twistVec e hsig u) (twistVec e hsig v) = g u v := by
  have hbasis :
      ∀ a b : Fin d, g (twistVec e hsig (e a)) (twistVec e hsig (e b)) = g (e a) (e b) := by
    intro a b
    rw [twistVec_basis, twistVec_basis, map_smul, map_smul, LinearMap.smul_apply,
      smul_eq_mul, smul_eq_mul, he]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ← mul_assoc, hsig.mul_self a, one_mul]
    · simp [hab]
  have hu : u = ∑ a : Fin d, e.repr u a • e a := (e.sum_repr u).symm
  have hv : v = ∑ b : Fin d, e.repr v b • e b := (e.sum_repr v).symm
  conv_lhs => rw [hu, hv]
  conv_rhs => rw [hu, hv]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hbasis]

/-- The vector twist `twistVec e hsig` is a reflection on `(V, g)`. -/
theorem isReflection_twistVec {d : ℕ} {g : LinearMap.BilinForm ℝ V}
    (e : Module.Basis (Fin d) ℝ V) {sig : Fin d → ℝ} (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0) :
    IsReflection (fun u v ↦ g u v) (twistVec e hsig).toLinearMap := by
  rw [isReflection_iff]
  exact ⟨twistVec_involutive e hsig, twistVec_isometry e hsig he⟩

/-- Structural twist automorphism `ρ` on `CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)`
induced by `twistVec e hsig`. -/
def cliffordTwistAlg {d : ℕ}
    {g : LinearMap.BilinForm ℝ V} (e : Module.Basis (Fin d) ℝ V)
    {sig : Fin d → ℝ} (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0) :
    CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ]
      CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) :=
  cliffordAlgOfBilinIsometry (twistVec e hsig) (twistVec_isometry e hsig he)

/-- Definitional unfolding of `cliffordTwistAlg`. -/
theorem cliffordTwistAlg_def {d : ℕ}
    {g : LinearMap.BilinForm ℝ V} (e : Module.Basis (Fin d) ℝ V)
    {sig : Fin d → ℝ} (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0) :
    cliffordTwistAlg e hsig he =
      cliffordAlgOfBilinIsometry (twistVec e hsig) (twistVec_isometry e hsig he) := by rfl

@[simp] theorem cliffordTwistAlg_realVec {d : ℕ}
    {g : LinearMap.BilinForm ℝ V} (e : Module.Basis (Fin d) ℝ V)
    {sig : Fin d → ℝ} (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0) (v : V) :
    cliffordTwistAlg e hsig he (realVec (bilinQuadForm g) v) =
      realVec (bilinQuadForm g) (twistVec e hsig v) :=
  cliffordAlgOfBilinIsometry_realVec (twistVec e hsig) (twistVec_isometry e hsig he) v

/-- Action of `cliffordTwistAlg` on an orthonormal basis vector `e a`. -/
theorem cliffordTwistAlg_realVec_basis {d : ℕ}
    {g : LinearMap.BilinForm ℝ V} (e : Module.Basis (Fin d) ℝ V)
    {sig : Fin d → ℝ} (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0) (a : Fin d) :
    cliffordTwistAlg e hsig he (realVec (bilinQuadForm g) (e a)) =
      (sig a : ℂ) • realVec (bilinQuadForm g) (e a) := by
  rw [cliffordTwistAlg_realVec, twistVec_basis e hsig a, realVec_smul_eq_complex_smul]

/-- Structural grading automorphism `χ` on `CliffordAlgebra (Q.baseChange ℂ)` acting by `-1` on
embedded real vectors. -/
def cliffordGradingAlg (Q : QuadraticForm ℝ V) :
    CliffordAlgebra (Q.baseChange ℂ) ≃ₐ[ℂ] CliffordAlgebra (Q.baseChange ℂ) :=
  CliffordAlgebra.involuteEquiv

/-- Definitional unfolding of `cliffordGradingAlg`. -/
theorem cliffordGradingAlg_def (Q : QuadraticForm ℝ V) :
    cliffordGradingAlg Q = CliffordAlgebra.involuteEquiv := by rfl

theorem cliffordGradingAlg_apply (Q : QuadraticForm ℝ V)
    (x : CliffordAlgebra (Q.baseChange ℂ)) :
    cliffordGradingAlg Q x = CliffordAlgebra.involute x := by rfl

@[simp] theorem cliffordGradingAlg_realVec (Q : QuadraticForm ℝ V) (v : V) :
    cliffordGradingAlg Q (realVec Q v) = -realVec Q v := by
  rw [cliffordGradingAlg_apply, realVec_apply, CliffordAlgebra.involute_ι]

/-- Vector negation `-id : V →ₗ[ℝ] V` underlying the grading automorphism `χ` is a reflection on
`(V, g)`. -/
theorem isReflection_gradingVec (g : LinearMap.BilinForm ℝ V) :
    IsReflection (fun u v ↦ g u v) (-LinearMap.id : V →ₗ[ℝ] V) := by
  rw [isReflection_iff]
  exact ⟨fun v ↦ by simp, fun u v ↦ by simp⟩

/-- Induced real-linear complex conjugation involution `v ↦ v̄` on `V` when entrywise matrix
conjugation `matConj` preserves `Ψ(V)`. -/
def vecConjOfRep {N : Type*} [Fintype N] [DecidableEq N] {Q : QuadraticForm ℝ V}
    (Ψ : CliffordAlgebra (Q.baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hconj : IsConjInvariantRep Q Ψ) : V ≃ₗ[ℝ] V :=
  let f : V → V := fun v ↦ (hconj v).choose
  have hf : ∀ v : V, Ψ (realVec Q (f v)) = matConj (Ψ (realVec Q v)) := fun v ↦
    (hconj v).choose_spec.symm
  have hinj : Function.Injective (fun v : V ↦ Ψ (realVec Q v)) :=
    Ψ.injective.comp (realVec_injective Q)
  LinearEquiv.ofInvolutive
    { toFun := f
      map_add' := fun u v ↦ hinj <| by simp only [map_add, hf, matConj_add]
      map_smul' := fun r v ↦ hinj <| by
        change Ψ (realVec Q (f (r • v))) = Ψ (realVec Q (r • f v))
        rw [realVec_smul_eq_complex_smul, map_smul, hf, realVec_smul_eq_complex_smul, map_smul,
          matConj_smul, Complex.star_def, Complex.conj_ofReal, hf] }
    fun v ↦ hinj <| by
      change Ψ (realVec Q (f (f v))) = Ψ (realVec Q v)
      rw [hf, hf, matConj_matConj]

/-- Image of `vecConjOfRep Ψ hconj v` under `Ψ ∘ realVec Q` equals `matConj (Ψ (realVec Q v))`. -/
theorem vecConjOfRep_apply {N : Type*} [Fintype N] [DecidableEq N] {Q : QuadraticForm ℝ V}
    (Ψ : CliffordAlgebra (Q.baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hconj : IsConjInvariantRep Q Ψ) (v : V) :
    Ψ (realVec Q (vecConjOfRep Ψ hconj v)) = matConj (Ψ (realVec Q v)) :=
  (hconj v).choose_spec.symm

@[simp] theorem vecConjOfRep_involutive {N : Type*} [Fintype N] [DecidableEq N]
    {Q : QuadraticForm ℝ V} (Ψ : CliffordAlgebra (Q.baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hconj : IsConjInvariantRep Q Ψ) (v : V) :
    vecConjOfRep Ψ hconj (vecConjOfRep Ψ hconj v) = v := by
  refine realVec_injective Q (Ψ.injective ?_)
  rw [vecConjOfRep_apply, vecConjOfRep_apply, matConj_matConj]

/-- Induced vector conjugation `vecConjOfRep Ψ hconj` preserves any symmetric bilinear form `g`. -/
theorem vecConjOfRep_isometry {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hconj : IsConjInvariantRep (bilinQuadForm g) Ψ) (u v : V) :
    g (vecConjOfRep Ψ hconj u) (vecConjOfRep Ψ hconj v) = g u v := by
  obtain ⟨i₀⟩ := ‹Nonempty N›
  have hsq : ∀ w : V, g (vecConjOfRep Ψ hconj w) (vecConjOfRep Ψ hconj w) = g w w := fun w ↦ by
    have h := congrArg matConj (congrArg Ψ (realVec_sq g w))
    rw [map_smul, map_one, matConj_smul, matConj_one, Complex.star_def, Complex.conj_ofReal,
      map_mul, matConj_mul, ← vecConjOfRep_apply Ψ hconj w, ← map_mul, realVec_sq,
      map_smul, map_one] at h
    simpa [Matrix.smul_apply, Matrix.one_apply] using congrArg (fun M : Matrix N N ℂ ↦ M i₀ i₀) h
  have hp := hsq (u + v)
  rw [map_add, g.add_left, g.add_right, g.add_right, g.add_left, g.add_right, g.add_right,
    hsq u, hsq v, hg.eq (vecConjOfRep Ψ hconj v) (vecConjOfRep Ψ hconj u), hg.eq v u] at hp
  linarith

/-- Vector negation composed with `vecConjOfRep` (`v ↦ -v̄`) is a reflection on `(V, g)`. -/
theorem isReflection_chargeVec {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hconj : IsConjInvariantRep (bilinQuadForm g) Ψ) :
    IsReflection (fun u v ↦ g u v) (-(vecConjOfRep Ψ hconj).toLinearMap) := by
  rw [isReflection_iff]
  exact ⟨fun v ↦ by simp, fun u v ↦ by simp [vecConjOfRep_isometry hg Ψ hconj]⟩

/-- Structural charge-conjugation automorphism `κ` on
`CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)` acting on real vectors by `κ(v) = -v̄`. -/
def cliffordChargeAlg {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hconj : IsConjInvariantRep (bilinQuadForm g) Ψ) :
    CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ]
      CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) :=
  let negV : V ≃ₗ[ℝ] V :=
    { toFun := fun v ↦ -v, invFun := fun v ↦ -v, left_inv := neg_neg, right_inv := neg_neg,
      map_add' := neg_add, map_smul' := fun r v ↦ by simp }
  cliffordAlgOfBilinIsometry ((vecConjOfRep Ψ hconj).trans negV) fun u v ↦ by
    simp only [LinearEquiv.trans_apply, negV, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, g.neg_left, g.neg_right, neg_neg, vecConjOfRep_isometry hg Ψ hconj]

@[simp] theorem cliffordChargeAlg_realVec {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hconj : IsConjInvariantRep (bilinQuadForm g) Ψ) (v : V) :
    cliffordChargeAlg hg Ψ hconj (realVec (bilinQuadForm g) v) =
      -realVec (bilinQuadForm g) (vecConjOfRep Ψ hconj v) := by
  rw [cliffordChargeAlg, cliffordAlgOfBilinIsometry_realVec]
  exact map_neg (realVec (bilinQuadForm g)) (vecConjOfRep Ψ hconj v)

/-- Equivalent characterization `κ(v) = χ(v̄)` of charge conjugation on real vectors. -/
theorem cliffordChargeAlg_realVec_eq_grading {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hconj : IsConjInvariantRep (bilinQuadForm g) Ψ) (v : V) :
    cliffordChargeAlg hg Ψ hconj (realVec (bilinQuadForm g) v) =
      cliffordGradingAlg (bilinQuadForm g)
        (realVec (bilinQuadForm g) (vecConjOfRep Ψ hconj v)) := by
  rw [cliffordChargeAlg_realVec, cliffordGradingAlg_realVec]

/-- Under a signed-Hermitian representation `Ψ`, the twist `ρ` acts on real vectors as conjugate
transposition `Ψ(ρ(v)) = Ψ(v)†`. -/
theorem cliffordTwistAlg_realVec_eq_conjTranspose {d : ℕ} {N : Type*}
    [Fintype N] [DecidableEq N] {g : LinearMap.BilinForm ℝ V}
    (e : Module.Basis (Fin d) ℝ V) {sig : Fin d → ℝ} (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hadj : IsSignedHermitianRep g e sig Ψ) (v : V) :
    Ψ (cliffordTwistAlg e hsig he (realVec (bilinQuadForm g) v)) =
      Matrix.conjTranspose (Ψ (realVec (bilinQuadForm g) v)) := by
  have hv : v = ∑ a : Fin d, e.repr v a • e a := (e.sum_repr v).symm
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  rw [map_sum, map_sum, map_sum, map_sum, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [realVec_smul_eq_complex_smul, map_smul, map_smul, cliffordTwistAlg_realVec_basis,
    map_smul, map_smul, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    hadj a, smul_comm]

/-- Under signed-Hermiticity and conjugation invariance of `Ψ`, vector conjugation `v ↦ v̄`
commutes with the vector reflection `twistVec e hsig`. -/
theorem vecConjOfRep_commute_twistVec {d : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    {g : LinearMap.BilinForm ℝ V} (e : Module.Basis (Fin d) ℝ V)
    {sig : Fin d → ℝ} (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hadj : IsSignedHermitianRep g e sig Ψ)
    (hconj : IsConjInvariantRep (bilinQuadForm g) Ψ) (v : V) :
    vecConjOfRep Ψ hconj (twistVec e hsig v) = twistVec e hsig (vecConjOfRep Ψ hconj v) := by
  refine realVec_injective (bilinQuadForm g) (Ψ.injective ?_)
  rw [vecConjOfRep_apply, ← cliffordTwistAlg_realVec e hsig he v,
    cliffordTwistAlg_realVec_eq_conjTranspose e hsig he Ψ hadj v,
    ← cliffordTwistAlg_realVec e hsig he,
    cliffordTwistAlg_realVec_eq_conjTranspose e hsig he Ψ hadj,
    vecConjOfRep_apply, matConj_conjTranspose]

/-- Transpose and conjugate-twist identities `Ψ(ρ(v̄)) = Ψ(v)ᵀ = matConj (Ψ(ρ(v)))` for real
vectors `v : V`. -/
theorem cliffordTwistAlg_realVec_conj_eq {d : ℕ} {N : Type*}
    [Fintype N] [DecidableEq N] {g : LinearMap.BilinForm ℝ V}
    (e : Module.Basis (Fin d) ℝ V) {sig : Fin d → ℝ} (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hadj : IsSignedHermitianRep g e sig Ψ)
    (hconj : IsConjInvariantRep (bilinQuadForm g) Ψ) (v : V) :
    Ψ (cliffordTwistAlg e hsig he
      (realVec (bilinQuadForm g) (vecConjOfRep Ψ hconj v))) =
      Matrix.transpose (Ψ (realVec (bilinQuadForm g) v)) ∧
    Ψ (cliffordTwistAlg e hsig he
      (realVec (bilinQuadForm g) (vecConjOfRep Ψ hconj v))) =
      matConj (Ψ (cliffordTwistAlg e hsig he (realVec (bilinQuadForm g) v))) := by
  have h1 : Ψ (cliffordTwistAlg e hsig he
      (realVec (bilinQuadForm g) (vecConjOfRep Ψ hconj v))) =
      Matrix.transpose (Ψ (realVec (bilinQuadForm g) v)) := by
    rw [cliffordTwistAlg_realVec_eq_conjTranspose e hsig he Ψ hadj, vecConjOfRep_apply,
      conjTranspose_matConj_eq_transpose]
  refine ⟨h1, ?_⟩
  rw [h1, cliffordTwistAlg_realVec_eq_conjTranspose e hsig he Ψ hadj,
    matConj_conjTranspose_eq_transpose]

end StructuralDefs

/-! ### 2. Involutivity and Eigenspaces (`\label{PropInvol}`, `L1012–1017`) -/

section InvolutivityAndEigenspaces

/-- The `+1`-eigenspace `{x : A | α x = x}` of a `ℂ`-algebra automorphism `α : A ≃ₐ[ℂ] A`. -/
@[expose] def involPosSubmodule {A : Type*} [Ring A] [Algebra ℂ A] (α : A ≃ₐ[ℂ] A) :
    Submodule ℂ A where
  carrier := {x : A | α x = x}
  add_mem' {x y} hx hy := by
    change α (x + y) = x + y
    rw [map_add, hx, hy]
  zero_mem' := map_zero α
  smul_mem' c {x} hx := by
    change α (c • x) = c • x
    rw [map_smul, hx]

/-- The `-1`-eigenspace `{x : A | α x = -x}` of a `ℂ`-algebra automorphism `α : A ≃ₐ[ℂ] A`. -/
@[expose] def involNegSubmodule {A : Type*} [Ring A] [Algebra ℂ A] (α : A ≃ₐ[ℂ] A) :
    Submodule ℂ A where
  carrier := {x : A | α x = -x}
  add_mem' {x y} hx hy := by
    change α (x + y) = -(x + y)
    rw [map_add, hx, hy, neg_add]
  zero_mem' := by change α 0 = -0; rw [map_zero, neg_zero]
  smul_mem' c {x} hx := by
    change α (c • x) = -(c • x)
    rw [map_smul, hx, smul_neg]

@[simp] theorem mem_involPosSubmodule_iff {A : Type*} [Ring A] [Algebra ℂ A] (α : A ≃ₐ[ℂ] A)
    {x : A} : x ∈ involPosSubmodule α ↔ α x = x := Iff.rfl

@[simp] theorem mem_involNegSubmodule_iff {A : Type*} [Ring A] [Algebra ℂ A] (α : A ≃ₐ[ℂ] A)
    {x : A} : x ∈ involNegSubmodule α ↔ α x = -x := Iff.rfl

/-- Canonical `+1`/`-1` eigenspace decomposition `x = (x + α x)/2 + (x - α x)/2` for any
involutive `ℂ`-algebra automorphism `α`. -/
theorem invol_eigenspace_decomp {A : Type*} [Ring A] [Algebra ℂ A] {α : A ≃ₐ[ℂ] A}
    (hα : ∀ y : A, α (α y) = y) (x : A) :
    (2 : ℂ)⁻¹ • (x + α x) ∈ involPosSubmodule α ∧
      (2 : ℂ)⁻¹ • (x - α x) ∈ involNegSubmodule α ∧
      x = (2 : ℂ)⁻¹ • (x + α x) + (2 : ℂ)⁻¹ • (x - α x) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_involPosSubmodule_iff, map_smul, map_add, hα x, add_comm]
  · rw [mem_involNegSubmodule_iff, map_smul, map_sub, hα x, ← smul_neg, neg_sub]
  · rw [← smul_add]
    have hsum : (x + α x) + (x - α x) = (2 : ℂ) • x := by rw [two_smul]; abel
    rw [hsum, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

/-- The `+1` and `-1` eigenspaces of any `ℂ`-algebra automorphism intersect trivially. -/
theorem involPosSubmodule_inf_involNegSubmodule {A : Type*} [Ring A] [Algebra ℂ A]
    (α : A ≃ₐ[ℂ] A) : involPosSubmodule α ⊓ involNegSubmodule α = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨hxpos, hxneg⟩ := Submodule.mem_inf.mp hx
  rw [mem_involPosSubmodule_iff] at hxpos
  rw [mem_involNegSubmodule_iff] at hxneg
  have h2 : (2 : ℂ) • x = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr (hxpos.symm.trans hxneg)
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- An involutive `ℂ`-algebra automorphism `α` induces an internal direct-sum decomposition
`A = A⁺ ⊕ A⁻` (`IsCompl (involPosSubmodule α) (involNegSubmodule α)`). -/
theorem isCompl_involSubmodules {A : Type*} [Ring A] [Algebra ℂ A] {α : A ≃ₐ[ℂ] A}
    (hα : ∀ y : A, α (α y) = y) :
    IsCompl (involPosSubmodule α) (involNegSubmodule α) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff, involPosSubmodule_inf_involNegSubmodule,
    Submodule.eq_top_iff']
  refine ⟨rfl, fun x ↦ ?_⟩
  obtain ⟨hp, hn, hdecomp⟩ := invol_eigenspace_decomp hα x
  rw [hdecomp]
  exact Submodule.add_mem_sup hp hn

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

@[simp] theorem cliffordTwistAlg_involutive {d : ℕ}
    {g : LinearMap.BilinForm ℝ V} (e : Module.Basis (Fin d) ℝ V)
    {sig : Fin d → ℝ} (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0)
    (x : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) :
    cliffordTwistAlg e hsig he (cliffordTwistAlg e hsig he x) = x := by
  let ρ := cliffordTwistAlg e hsig he
  have h1 : ρ.trans ρ = AlgEquiv.refl := cliffordAlgEquiv_ext fun v ↦ by simp [ρ]
  exact AlgEquiv.congr_fun h1 x

@[simp] theorem cliffordGradingAlg_involutive (Q : QuadraticForm ℝ V)
    (x : CliffordAlgebra (Q.baseChange ℂ)) :
    cliffordGradingAlg Q (cliffordGradingAlg Q x) = x := by
  simp [cliffordGradingAlg]

@[simp] theorem cliffordChargeAlg_involutive {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hconj : IsConjInvariantRep (bilinQuadForm g) Ψ)
    (x : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) :
    cliffordChargeAlg hg Ψ hconj (cliffordChargeAlg hg Ψ hconj x) = x := by
  let κ := cliffordChargeAlg hg Ψ hconj
  have h1 : κ.trans κ = AlgEquiv.refl := cliffordAlgEquiv_ext fun v ↦ by simp [κ]
  exact AlgEquiv.congr_fun h1 x

/-- The three structural automorphisms `ρ`, `χ`, and `κ` are involutions on `Cl(V, g)`. -/
theorem propInvol {d : ℕ} {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    (e : Module.Basis (Fin d) ℝ V) {sig : Fin d → ℝ} (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hconj : IsConjInvariantRep (bilinQuadForm g) Ψ)
    (x : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) :
    cliffordTwistAlg e hsig he (cliffordTwistAlg e hsig he x) = x ∧
      cliffordGradingAlg (bilinQuadForm g) (cliffordGradingAlg (bilinQuadForm g) x) = x ∧
      cliffordChargeAlg hg Ψ hconj (cliffordChargeAlg hg Ψ hconj x) = x :=
  ⟨cliffordTwistAlg_involutive e hsig he x, cliffordGradingAlg_involutive _ x,
    cliffordChargeAlg_involutive hg Ψ hconj x⟩

/-- Direct-sum `+1`/`-1` eigenspace splittings `Cl(V, g) = Cl⁺ ⊕ Cl⁻`, `Cl⁰ ⊕ Cl¹`, and
`Cl^{\bar 0} ⊕ Cl^{\bar 1}` induced respectively by `ρ`, `χ`, and `κ`. -/
theorem structural_eigenspace_decomp {d : ℕ} {N : Type*}
    [Fintype N] [DecidableEq N] [Nonempty N] {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    (e : Module.Basis (Fin d) ℝ V) {sig : Fin d → ℝ} (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hconj : IsConjInvariantRep (bilinQuadForm g) Ψ) :
    IsCompl (involPosSubmodule (cliffordTwistAlg e hsig he))
        (involNegSubmodule (cliffordTwistAlg e hsig he)) ∧
      IsCompl (involPosSubmodule (cliffordGradingAlg (bilinQuadForm g)))
        (involNegSubmodule (cliffordGradingAlg (bilinQuadForm g))) ∧
      IsCompl (involPosSubmodule (cliffordChargeAlg hg Ψ hconj))
        (involNegSubmodule (cliffordChargeAlg hg Ψ hconj)) :=
  ⟨isCompl_involSubmodules (cliffordTwistAlg_involutive e hsig he),
    isCompl_involSubmodules (cliffordGradingAlg_involutive (bilinQuadForm g)),
    isCompl_involSubmodules (cliffordChargeAlg_involutive hg Ψ hconj)⟩

/-- Positive-metric basis vectors `e_a` (`sig a = 1`) lie in the `+1`-eigenspace of `ρ`, while
negative-metric basis vectors (`sig a = -1`) lie in the `-1`-eigenspace of `ρ`. -/
theorem realVec_basis_mem_involSubmodule_cliffordTwistAlg {d : ℕ}
    {g : LinearMap.BilinForm ℝ V} (e : Module.Basis (Fin d) ℝ V)
    {sig : Fin d → ℝ} (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0) (a : Fin d) :
    (sig a = 1 →
      realVec (bilinQuadForm g) (e a) ∈ involPosSubmodule (cliffordTwistAlg e hsig he)) ∧
    (sig a = -1 →
      realVec (bilinQuadForm g) (e a) ∈ involNegSubmodule (cliffordTwistAlg e hsig he)) := by
  refine ⟨fun h1 ↦ ?_, fun hneg ↦ ?_⟩
  · rw [mem_involPosSubmodule_iff, cliffordTwistAlg_realVec_basis, h1, Complex.ofReal_one, one_smul]
  · rw [mem_involNegSubmodule_iff, cliffordTwistAlg_realVec_basis, hneg, Complex.ofReal_neg,
      Complex.ofReal_one, neg_one_smul]

end InvolutivityAndEigenspaces

/-! ### 3. Commutation and `B(H)`-Regularity -/

section CommutationAndRegularity

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The twist `ρ` and grading `χ` commute on `CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)`. -/
theorem cliffordTwistAlg_comm_cliffordGradingAlg {d : ℕ}
    {g : LinearMap.BilinForm ℝ V} (e : Module.Basis (Fin d) ℝ V)
    {sig : Fin d → ℝ} (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0)
    (x : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) :
    cliffordTwistAlg e hsig he (cliffordGradingAlg (bilinQuadForm g) x) =
      cliffordGradingAlg (bilinQuadForm g) (cliffordTwistAlg e hsig he x) := by
  let ρ := cliffordTwistAlg e hsig he
  let χ := cliffordGradingAlg (bilinQuadForm g)
  have h1 : χ.trans ρ = ρ.trans χ := cliffordAlgEquiv_ext fun v ↦ by simp [ρ, χ]
  exact AlgEquiv.congr_fun h1 x

/-- The twist `ρ` and charge conjugation `κ` commute on
`CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)`. -/
theorem cliffordTwistAlg_comm_cliffordChargeAlg {d : ℕ} {N : Type*}
    [Fintype N] [DecidableEq N] [Nonempty N] {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    (e : Module.Basis (Fin d) ℝ V) {sig : Fin d → ℝ} (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hadj : IsSignedHermitianRep g e sig Ψ) (hconj : IsConjInvariantRep (bilinQuadForm g) Ψ)
    (x : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) :
    cliffordTwistAlg e hsig he (cliffordChargeAlg hg Ψ hconj x) =
      cliffordChargeAlg hg Ψ hconj (cliffordTwistAlg e hsig he x) := by
  let ρ := cliffordTwistAlg e hsig he
  let κ := cliffordChargeAlg hg Ψ hconj
  have h1 : κ.trans ρ = ρ.trans κ := cliffordAlgEquiv_ext fun v ↦ by
    simp [ρ, κ, vecConjOfRep_commute_twistVec e hsig he Ψ hadj hconj]
  exact AlgEquiv.congr_fun h1 x

/-- Charge conjugation `κ` and grading `χ` commute on
`CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)`. -/
theorem cliffordChargeAlg_comm_cliffordGradingAlg {N : Type*} [Fintype N] [DecidableEq N]
    [Nonempty N] {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hconj : IsConjInvariantRep (bilinQuadForm g) Ψ)
    (x : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) :
    cliffordChargeAlg hg Ψ hconj (cliffordGradingAlg (bilinQuadForm g) x) =
      cliffordGradingAlg (bilinQuadForm g) (cliffordChargeAlg hg Ψ hconj x) := by
  let κ := cliffordChargeAlg hg Ψ hconj
  let χ := cliffordGradingAlg (bilinQuadForm g)
  have h1 : χ.trans κ = κ.trans χ := cliffordAlgEquiv_ext fun v ↦ by simp [κ, χ]
  exact AlgEquiv.congr_fun h1 x

/-- Pairwise commutation `ρ ∘ χ = χ ∘ ρ`, `ρ ∘ κ = κ ∘ ρ`, and `κ ∘ χ = χ ∘ κ` of the three
structural automorphisms on `Cl(V, g)`. -/
theorem propComStructAutom {d : ℕ} {N : Type*}
    [Fintype N] [DecidableEq N] [Nonempty N] {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    (e : Module.Basis (Fin d) ℝ V) {sig : Fin d → ℝ} (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hadj : IsSignedHermitianRep g e sig Ψ) (hconj : IsConjInvariantRep (bilinQuadForm g) Ψ)
    (x : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) :
    cliffordTwistAlg e hsig he (cliffordGradingAlg (bilinQuadForm g) x) =
        cliffordGradingAlg (bilinQuadForm g) (cliffordTwistAlg e hsig he x) ∧
      cliffordTwistAlg e hsig he (cliffordChargeAlg hg Ψ hconj x) =
        cliffordChargeAlg hg Ψ hconj (cliffordTwistAlg e hsig he x) ∧
      cliffordChargeAlg hg Ψ hconj (cliffordGradingAlg (bilinQuadForm g) x) =
        cliffordGradingAlg (bilinQuadForm g) (cliffordChargeAlg hg Ψ hconj x) :=
  ⟨cliffordTwistAlg_comm_cliffordGradingAlg e hsig he x,
    cliffordTwistAlg_comm_cliffordChargeAlg hg e hsig he Ψ hadj hconj x,
    cliffordChargeAlg_comm_cliffordGradingAlg hg Ψ hconj x⟩

/-- Transported to `Matrix N N ℂ` via a signed-Hermitian representation `Ψ`, the twist `ρ`
commutes with conjugate transposition. -/
theorem cliffordTwistAlg_conjTranspose {d : ℕ} {N : Type*}
    [Fintype N] [DecidableEq N] {g : LinearMap.BilinForm ℝ V}
    (e : Module.Basis (Fin d) ℝ V) {sig : Fin d → ℝ} (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hadj : IsSignedHermitianRep g e sig Ψ) (M : Matrix N N ℂ) :
    Ψ (cliffordTwistAlg e hsig he (Ψ.symm (Matrix.conjTranspose M))) =
      Matrix.conjTranspose (Ψ (cliffordTwistAlg e hsig he (Ψ.symm M))) := by
  refine star_transport_of_realVec Ψ (cliffordTwistAlg e hsig he) (fun v ↦ ?_) M
  rw [← cliffordTwistAlg_realVec_eq_conjTranspose e hsig he Ψ hadj v, Ψ.symm_apply_apply,
    cliffordTwistAlg_involutive,
    cliffordTwistAlg_realVec_eq_conjTranspose e hsig he Ψ hadj v,
    Matrix.conjTranspose_conjTranspose]

/-- Transported to `B(EuclideanSpace ℂ N)` via `Ψ` and `Matrix.toEuclideanCLM`, the structural
twist automorphism `ρ` satisfies the `B(H)`-regularity condition `ρ(O*) = (ρ⁻¹(O))*`. -/
theorem propRegKK {d : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    {g : LinearMap.BilinForm ℝ V} (e : Module.Basis (Fin d) ℝ V)
    {sig : Fin d → ℝ} (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hadj : IsSignedHermitianRep g e sig Ψ) :
    let Φ := Ψ.trans (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := N)).toAlgEquiv
    IsBRegular (Φ.symm.trans ((cliffordTwistAlg e hsig he).trans Φ)) := by
  intro Φ
  rw [isBRegular_iff]
  intro O
  let φM := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := N)
  let M : Matrix N N ℂ := φM.symm O
  have hρsymm : ∀ y, (cliffordTwistAlg e hsig he).symm y = cliffordTwistAlg e hsig he y :=
    fun y ↦ (cliffordTwistAlg e hsig he).symm_apply_eq.mpr
      (cliffordTwistAlg_involutive e hsig he y).symm
  rw [← φM.apply_symm_apply O]
  change Φ (cliffordTwistAlg e hsig he (Φ.symm (star (φM M)))) =
    star (Φ ((cliffordTwistAlg e hsig he).symm (Φ.symm (φM M))))
  rw [hρsymm]
  have h1 : star (φM M) = φM (Matrix.conjTranspose M) := by
    rw [← map_star φM, Matrix.star_eq_conjTranspose]
  have hΦM : ∀ A : Matrix N N ℂ, Φ.symm (φM A) = Ψ.symm A := fun A ↦ by
    change Ψ.symm (φM.symm (φM A)) = Ψ.symm A
    rw [φM.symm_apply_apply]
  have hΦA : ∀ x, Φ x = φM (Ψ x) := fun _ ↦ rfl
  rw [h1, hΦM, hΦM, hΦA, hΦA, cliffordTwistAlg_conjTranspose e hsig he Ψ hadj M,
    ← Matrix.star_eq_conjTranspose, map_star φM]

/-- Transported to `Matrix N N ℂ` via a signed-Hermitian representation `Ψ`, the grading `χ`
commutes with conjugate transposition. -/
theorem cliffordGradingAlg_conjTranspose {d : ℕ} {N : Type*}
    [Fintype N] [DecidableEq N] {g : LinearMap.BilinForm ℝ V}
    (e : Module.Basis (Fin d) ℝ V) {sig : Fin d → ℝ} (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hadj : IsSignedHermitianRep g e sig Ψ) (M : Matrix N N ℂ) :
    Ψ (cliffordGradingAlg (bilinQuadForm g) (Ψ.symm (Matrix.conjTranspose M))) =
      Matrix.conjTranspose (Ψ (cliffordGradingAlg (bilinQuadForm g) (Ψ.symm M))) := by
  refine star_transport_of_realVec Ψ (cliffordGradingAlg (bilinQuadForm g)) (fun v ↦ ?_) M
  rw [← cliffordTwistAlg_realVec_eq_conjTranspose e hsig he Ψ hadj v, Ψ.symm_apply_apply,
    ← cliffordTwistAlg_comm_cliffordGradingAlg, cliffordGradingAlg_realVec, map_neg, map_neg,
    cliffordTwistAlg_realVec_eq_conjTranspose e hsig he Ψ hadj v,
    map_neg, Matrix.conjTranspose_neg]

/-- Transported to `Matrix N N ℂ` via a signed-Hermitian conjugation-invariant representation `Ψ`,
charge conjugation `κ` commutes with conjugate transposition. -/
theorem cliffordChargeAlg_conjTranspose {d : ℕ} {N : Type*}
    [Fintype N] [DecidableEq N] [Nonempty N] {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    (e : Module.Basis (Fin d) ℝ V) {sig : Fin d → ℝ} (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hadj : IsSignedHermitianRep g e sig Ψ) (hconj : IsConjInvariantRep (bilinQuadForm g) Ψ)
    (M : Matrix N N ℂ) :
    Ψ (cliffordChargeAlg hg Ψ hconj (Ψ.symm (Matrix.conjTranspose M))) =
      Matrix.conjTranspose (Ψ (cliffordChargeAlg hg Ψ hconj (Ψ.symm M))) := by
  refine star_transport_of_realVec Ψ (cliffordChargeAlg hg Ψ hconj) (fun v ↦ ?_) M
  rw [← cliffordTwistAlg_realVec_eq_conjTranspose e hsig he Ψ hadj v, Ψ.symm_apply_apply,
    ← cliffordTwistAlg_comm_cliffordChargeAlg hg e hsig he Ψ hadj hconj,
    cliffordChargeAlg_realVec, map_neg, map_neg,
    cliffordTwistAlg_realVec_eq_conjTranspose e hsig he Ψ hadj,
    map_neg, Matrix.conjTranspose_neg]

end CommutationAndRegularity

end Papers.arxiv_2502_18105
