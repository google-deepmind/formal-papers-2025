module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viacheslav Goncharov, "An easier way to
   compute 2-cocycles coming from a reduction for semidirect products", arXiv:2509.16169v2,
   https://arxiv.org/abs/2509.16169, DOI: https://doi.org/10.1016/j.geomphys.2026.105878.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Papers.arxiv_2509_16169.CircleVirasoroBorel
public import Papers.arxiv_2509_16169.CoadjointOrbitSymplectic
public import Papers.arxiv_2509_16169.LoopSl2Cocycle
public import Papers.arxiv_2509_16169.SemidirectReduction
public import TauCeti.Algebra.Lie.Heisenberg.Basic
public import TauCeti.Geometry.Lie.Tangent.Prod
public import TauCeti.Geometry.Manifold.VectorField.LieBracket

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Prod
import TauCeti.Geometry.Lie.Adjoint.Units.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Shifting-Trick Orbit Term Counterexample and Non-Vacuity Witnesses (`arXiv:2509.16169v2`)

This module provides:
1. A counterexample on `TauCeti.heisenberg ℝ` and `(T^*\mathbb{R}, dq \wedge dp)` to literal
   equality `c_{res} = c_{stab}` in Section 2.3.2, Theorem 1
   (`2.3.2_The_theorem.tex`, lines 7–24 & 51–66) when `\gamma_{\mathfrak{g}}` does not vanish on
   `\mathfrak{g}_{(\eta, a)}`, together with a proof that the cocycles remain cohomologous.
2. Non-vacuity witnesses on `TauCeti.heisenberg ℝ`, on `GL_2(\mathbb{R})`
   (`coadjointOrbitSymplectomorphism_nonvacuous` for `CoadjointOrbitSymplectic`), and
   non-degenerate witnesses on the infinite-dimensional semidirect product Lie algebra
   `DiffBorelLieAlg` (`\mathfrak{h} = \mathrm{loopBorelIdeal} \neq \bot`,
   `\gamma = \mathrm{combinedCocycle}\,4\,1\,1 \neq 0`, `\eta = \mathrm{borelEta} \neq 0`,
   `a = 1`) for `stabilizerQuotientLieEquiv`, `kksSymplecticForm_orbitEquiv`,
   `residualMomentMap_isMomentMap`, and `residualCocycle_eq_stabCocycle_of_reductionDiagram`.
-/

public section

open LieModule.Cohomology Module TauCeti
open scoped Manifold ContDiff

namespace Papers.arxiv_2509_16169

/-! ### Canonical Heisenberg Setup and Symplectic Carrier `(T^*\mathbb{R}, dq \wedge dp)` -/

/-- The dual functional `\eta(A) = A_{0,2}` on `\mathfrak{heis}_3(\mathbb{R})`
(`TauCeti.heisenberg ℝ`), pairing with the central generator `heisenbergZ ℝ`. -/
@[expose] def heisEta : Dual ℝ (TauCeti.heisenberg ℝ) where
  toFun A := (A : Matrix (Fin 3) (Fin 3) ℝ) 0 2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem heisEta_apply (A : TauCeti.heisenberg ℝ) :
    heisEta A = (A : Matrix (Fin 3) (Fin 3) ℝ) 0 2 := rfl

theorem heisEta_heisenbergX : heisEta (heisenbergX ℝ) = 0 := by
  simp [heisEta_apply, coe_heisenbergX]

theorem heisEta_heisenbergY : heisEta (heisenbergY ℝ) = 0 := by
  simp [heisEta_apply, coe_heisenbergY]

theorem heisEta_heisenbergZ : heisEta (heisenbergZ ℝ) = 1 := by
  simp [heisEta_apply, coe_heisenbergZ]

/-- The central extension `2`-cocycle `\gamma_{\mathfrak{g}}(A, B) = -\eta([A, B])` on
`TauCeti.heisenberg ℝ` with trivial coefficients in `ℝ`. -/
@[expose] def heisCocycle :
    twoCocycle ℝ (TauCeti.heisenberg ℝ) (TrivialLieModule ℝ (TauCeti.heisenberg ℝ) ℝ) :=
  mkRealTwoCocycle
    { toFun := fun A ↦
        { toFun := fun B ↦ -heisEta ⁅A, B⁆
          map_add' := fun B₁ B₂ ↦ by rw [lie_add, map_add, neg_add]
          map_smul' := fun r B ↦ by simp [lie_smul] }
      map_add' := fun A₁ A₂ ↦ by
        ext B
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [add_lie, map_add, neg_add]
      map_smul' := fun r A ↦ by ext B; simp [smul_lie] }
    (fun A ↦ by simp)
    (fun A B C ↦ by
      change -heisEta ⁅A, ⁅B, C⁆⁆ = -heisEta ⁅⁅A, B⁆, C⁆ + -heisEta ⁅B, ⁅A, C⁆⁆
      rw [lie_lie_heisenberg_eq_zero, lie_lie_heisenberg_eq_zero', lie_lie_heisenberg_eq_zero',
        map_zero, neg_zero, add_zero])

theorem realTwoCochainEval_heisCocycle (A B : TauCeti.heisenberg ℝ) :
    realTwoCochainEval heisCocycle.1 A B = -heisEta ⁅A, B⁆ :=
  (TrivialLieModule.equiv ℝ (TauCeti.heisenberg ℝ) ℝ).apply_symm_apply _

theorem realTwoCochainEval_heisCocycle_eq_matrix (A B : TauCeti.heisenberg ℝ) :
    realTwoCochainEval heisCocycle.1 A B =
      -((A : Matrix (Fin 3) (Fin 3) ℝ) 0 1 * (B : Matrix (Fin 3) (Fin 3) ℝ) 1 2 -
        (B : Matrix (Fin 3) (Fin 3) ℝ) 0 1 * (A : Matrix (Fin 3) (Fin 3) ℝ) 1 2) := by
  rw [realTwoCochainEval_heisCocycle, lie_eq_smul_heisenbergZ, map_smul, heisEta_heisenbergZ,
    smul_eq_mul, mul_one]

/-- Every element of `\mathfrak{heis}_3(\mathbb{R})` lies in `\mathfrak{g}_{(\eta, 1)}`
for `heisCocycle` and `heisEta`. -/
theorem mem_heisStabilizer (v : TauCeti.heisenberg ℝ) :
    v ∈ affineCoadjointStabilizer heisCocycle heisEta 1 := by
  rw [mem_affineCoadjointStabilizer_iff]
  intro w
  rw [realTwoCochainEval_heisCocycle, one_mul, add_neg_cancel]

/-- The continuous bilinear symplectic form `\omega_0((q_1, p_1), (q_2, p_2)) = q_1 p_2 - p_1 q_2`
on `T^*\mathbb{R} = \mathbb{R} \times \mathbb{R}`. -/
@[expose] noncomputable def canonicalSymplecticBilin : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) -
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)

@[simp]
theorem canonicalSymplecticBilin_apply (v w : ℝ × ℝ) :
    canonicalSymplecticBilin v w = v.1 * w.2 - v.2 * w.1 := rfl

/-- The canonical symplectic `2`-form `\omega = dq \wedge dp` on
`T^*\mathbb{R} = \mathbb{R} \times \mathbb{R}`. -/
@[expose] noncomputable def canonicalSymplecticForm :
    SmoothTwoForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
  SmoothTwoForm.const canonicalSymplecticBilin

theorem canonicalSymplecticForm_eval₂ (m : ℝ × ℝ) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) m) :
    SmoothBundleForm.eval₂ canonicalSymplecticForm m v w =
      (NormedSpace.fromTangentSpace m v).1 * (NormedSpace.fromTangentSpace m w).2 -
        (NormedSpace.fromTangentSpace m v).2 * (NormedSpace.fromTangentSpace m w).1 :=
  SmoothTwoForm.const_apply canonicalSymplecticBilin (fun v ↦ by simp; ring) m v w

/-- `canonicalSymplecticForm` is a genuine symplectic form (closed and fiberwise nondegenerate)
on `T^*\mathbb{R} = \mathbb{R} \times \mathbb{R}`. -/
theorem canonicalSymplecticForm_isSymplectic : canonicalSymplecticForm.IsSymplectic where
  isClosed := by
    rw [canonicalSymplecticForm, SmoothTwoForm.const_eq]
    exact SmoothForm.isClosed_const _
  isNondegenerate := SmoothTwoForm.isNondegenerate_iff_separatingLeft.2 fun m v hv ↦ by
    have h1 := hv ((NormedSpace.fromTangentSpace m).symm (0, 1))
    have h2 := hv ((NormedSpace.fromTangentSpace m).symm (1, 0))
    rw [canonicalSymplecticForm_eval₂, ContinuousLinearEquiv.apply_symm_apply] at h1 h2
    simp only [mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero] at h1 h2
    apply (NormedSpace.fromTangentSpace m).injective
    rw [map_zero]
    ext <;> assumption

/-- The trivial infinitesimal Lie algebra action on
`T^*\mathbb{R} = \mathbb{R} \times \mathbb{R}`. -/
@[expose] noncomputable def zeroInfinitesimalAction
    (𝔤' : Type*) [LieRing 𝔤'] [LieAlgebra ℝ 𝔤'] :
    InfinitesimalAction 𝔤' 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) where
  toLinearMap := 0
  contMDiff_toLinearMap' _ :=
    contMDiff_vectorSpace_iff_contDiff.2 (contDiff_const (c := ((0, 0) : ℝ × ℝ)))
  toLinearMap_lie' _ _ := by
    funext x
    change ((0, 0) : ℝ × ℝ) =
      -VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ) (fun _ ↦ ((0, 0) : ℝ × ℝ))
        (fun _ ↦ ((0, 0) : ℝ × ℝ)) x
    simp [VectorField.mlieBracket_const_model_space]
    rfl

@[simp]
theorem zeroInfinitesimalAction_apply
    {𝔤' : Type*} [LieRing 𝔤'] [LieAlgebra ℝ 𝔤'] (ξ : 𝔤') (x : ℝ × ℝ) :
    zeroInfinitesimalAction 𝔤' ξ x = 0 := rfl

/-- Any constant dual-valued map is a moment map for `zeroInfinitesimalAction` with respect to
`canonicalSymplecticForm`. -/
theorem isMomentMap_zeroAction_const
    (𝔤' : Type*) [LieRing 𝔤'] [LieAlgebra ℝ 𝔤'] (ν : Dual ℝ 𝔤') :
    canonicalSymplecticForm.IsMomentMap (zeroInfinitesimalAction 𝔤') (fun _ : ℝ × ℝ ↦ ν) := by
  rw [SmoothTwoForm.isMomentMap_iff]
  intro ξ
  refine ⟨contMDiff_const, SmoothTwoForm.isHamiltonianVectorField_iff.2 fun x v ↦ ?_⟩
  change SmoothBundleForm.eval₂ canonicalSymplecticForm x 0 v =
    mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun _ ↦ ν ξ) x v
  rw [SmoothBundleForm.eval₂_zero_left, mvfderiv_const]
  rfl

private theorem heisenbergX_ne_zero : heisenbergX ℝ ≠ 0 := by
  intro h
  have h01 := congrArg (fun A : TauCeti.heisenberg ℝ ↦ (A : Matrix (Fin 3) (Fin 3) ℝ) 0 1) h
  simp [coe_heisenbergX] at h01

private theorem heisenbergY_ne_zero : heisenbergY ℝ ≠ 0 := by
  intro h
  have h12 := congrArg (fun A : TauCeti.heisenberg ℝ ↦ (A : Matrix (Fin 3) (Fin 3) ℝ) 1 2) h
  simp [coe_heisenbergY] at h12

/-- Every element of `\mathfrak{heis}_3(\mathbb{R})` lies in `\mathfrak{g}_{(0, 1)}` when both
the functional and the central cocycle vanish. -/
theorem mem_heisStabilizer_zero (v : TauCeti.heisenberg ℝ) :
    v ∈ affineCoadjointStabilizer
      (0 : twoCocycle ℝ (TauCeti.heisenberg ℝ) (TrivialLieModule ℝ (TauCeti.heisenberg ℝ) ℝ))
      (0 : Dual ℝ (TauCeti.heisenberg ℝ)) 1 := by
  rw [mem_affineCoadjointStabilizer_iff]
  intro w
  simp only [LinearMap.zero_apply, realTwoCochainEval_apply, ZeroMemClass.coe_zero,
    zero_add, one_mul, EmbeddingLike.map_eq_zero_iff]
  rfl

/-! ### Counterexample to Literal Equality in Theorem 1 -/

/-- **Counterexample to literal equality `c_{res} = c_{stab}` in Theorem 1**:
with `\mathfrak{g} = \mathrm{TauCeti.heisenberg}\,\mathbb{R}`, `\mathfrak{h} = \bot`,
`\eta = \mathrm{heisEta}`, `a = 1`, `\gamma_{\mathfrak{g}} = \mathrm{heisCocycle}`, and the
Hamiltonian `\mathfrak{g}`-action on `(T^*\mathbb{R}, dq \wedge dp)` with `\mu \equiv \eta` and
`\overline{\mu} \equiv 0`, every hypothesis of Theorem 1 holds, yet for
`X = \mathrm{heisenbergX}\,\mathbb{R}, Y = \mathrm{heisenbergY}\,\mathbb{R}`,
`c_{res}(pr(X), pr(Y)) = 0 \neq -1 = c_{stab}(X, Y)`. -/
theorem mainTh_literal_equality_false_without_cocycle_vanishing :
    let σ := canonicalSymplecticForm
    let aM := zeroInfinitesimalAction (TauCeti.heisenberg ℝ)
    let μ : ℝ × ℝ → Dual ℝ (TauCeti.heisenberg ℝ) := fun _ ↦ heisEta
    let hIdeal : LieIdeal ℝ (TauCeti.heisenberg ℝ) := ⊥
    let σred := canonicalSymplecticForm
    let ares := zeroInfinitesimalAction (TauCeti.heisenberg ℝ ⧸ hIdeal)
    let μres : ℝ × ℝ → Dual ℝ (TauCeti.heisenberg ℝ ⧸ hIdeal) := fun _ ↦ 0
    let m₀ : ℝ × ℝ := (0, 0)
    let e₁ : affineCoadjointStabilizer heisCocycle heisEta 1 :=
      ⟨heisenbergX ℝ, mem_heisStabilizer _⟩
    let e₂ : affineCoadjointStabilizer heisCocycle heisEta 1 :=
      ⟨heisenbergY ℝ, mem_heisStabilizer _⟩
    σ.IsSymplectic ∧ σ.IsMomentMap aM μ ∧ σred.IsMomentMap ares μres ∧
    IsCompl (affineCoadjointStabilizer heisCocycle heisEta 1).toSubmodule hIdeal.toSubmodule ∧
    (∀ x y : affineCoadjointStabilizer heisCocycle heisEta 1,
      SmoothBundleForm.eval₂ σred m₀ (ares (LieIdeal.mkQ hIdeal (x : TauCeti.heisenberg ℝ)) m₀)
          (ares (LieIdeal.mkQ hIdeal (y : TauCeti.heisenberg ℝ)) m₀) =
        SmoothBundleForm.eval₂ σ m₀ (aM (x : TauCeti.heisenberg ℝ) m₀)
          (aM (y : TauCeti.heisenberg ℝ) m₀)) ∧
    (∀ z : affineCoadjointStabilizer heisCocycle heisEta 1,
      μres m₀ (LieIdeal.mkQ hIdeal (z : TauCeti.heisenberg ℝ)) =
        μ m₀ (z : TauCeti.heisenberg ℝ) - heisEta (z : TauCeti.heisenberg ℝ)) ∧
    realTwoCochainEval (σred.momentCocycle ares μres m₀)
        (LieIdeal.mkQ hIdeal (e₁ : TauCeti.heisenberg ℝ))
        (LieIdeal.mkQ hIdeal (e₂ : TauCeti.heisenberg ℝ)) ≠
      realTwoCochainEval
        (σ.momentCocycle (aM.comp (affineCoadjointStabilizer heisCocycle heisEta 1).incl)
          (fun m' ↦ (μ m').comp
            (affineCoadjointStabilizer heisCocycle heisEta 1).incl.toLinearMap) m₀)
        e₁ e₂ := by
  refine ⟨canonicalSymplecticForm_isSymplectic,
    isMomentMap_zeroAction_const (TauCeti.heisenberg ℝ) heisEta,
    isMomentMap_zeroAction_const
      (TauCeti.heisenberg ℝ ⧸ (⊥ : LieIdeal ℝ (TauCeti.heisenberg ℝ))) 0,
    ?_, fun _ _ ↦ by simp, fun _ ↦ by simp, ?_⟩
  · have htop : (affineCoadjointStabilizer heisCocycle heisEta 1).toSubmodule = ⊤ :=
      eq_top_iff.2 fun v _ ↦ mem_heisStabilizer v
    rw [htop]
    exact isCompl_top_bot
  · simp only [realTwoCochainEval_apply, SmoothTwoForm.momentCocycle_apply,
      LinearEquiv.apply_symm_apply, LinearMap.coe_comp, Function.comp_apply,
      LieIdeal.mkQ_apply, zeroInfinitesimalAction_apply, SmoothBundleForm.eval₂_self,
      InfinitesimalAction.comp_apply, LieSubalgebra.coe_incl, LieHom.coe_toLinearMap,
      zero_sub, ne_eq, LieSubalgebra.coe_bracket]
    rw [lie_heisenbergX_heisenbergY, heisEta_heisenbergZ]
    norm_num

/-- On the counterexample of `mainTh_literal_equality_false_without_cocycle_vanishing`, the
pulled-back residual `2`-cocycle and the stabilizer `2`-cocycle are cohomologous in
`H^2(\mathfrak{g}_{(\eta, 1)}, \mathbb{R})`. -/
theorem mainTh_counterexample_areCohomologous :
    let σ := canonicalSymplecticForm
    let aM := zeroInfinitesimalAction (TauCeti.heisenberg ℝ)
    let μ : ℝ × ℝ → Dual ℝ (TauCeti.heisenberg ℝ) := fun _ ↦ heisEta
    let hIdeal : LieIdeal ℝ (TauCeti.heisenberg ℝ) := ⊥
    let σred := canonicalSymplecticForm
    let ares := zeroInfinitesimalAction (TauCeti.heisenberg ℝ ⧸ hIdeal)
    let μres : ℝ × ℝ → Dual ℝ (TauCeti.heisenberg ℝ ⧸ hIdeal) := fun _ ↦ 0
    let m₀ : ℝ × ℝ := (0, 0)
    let stab := affineCoadjointStabilizer heisCocycle heisEta 1
    let hμ : σ.IsMomentMap (aM.comp stab.incl)
        (fun m' ↦ (μ m').comp stab.incl.toLinearMap) :=
      (isMomentMap_zeroAction_const (TauCeti.heisenberg ℝ) heisEta).comp stab.incl
    let hμred : σred.IsMomentMap ares μres :=
      isMomentMap_zeroAction_const (TauCeti.heisenberg ℝ ⧸ hIdeal) 0
    AreCohomologousTwoCocycles
      (pullbackTwoCocycle ((LieIdeal.mkQ hIdeal).comp stab.incl)
        ⟨σred.momentCocycle ares μres m₀,
          hμred.momentCocycle_mem_twoCocycle canonicalSymplecticForm_isSymplectic.isClosed m₀⟩)
      ⟨σ.momentCocycle (aM.comp stab.incl)
          (fun m' ↦ (μ m').comp stab.incl.toLinearMap) m₀,
        hμ.momentCocycle_mem_twoCocycle canonicalSymplecticForm_isSymplectic.isClosed m₀⟩ :=
  residualCocycle_areCohomologousTwoCocycles
    (⊥ : LieIdeal ℝ (TauCeti.heisenberg ℝ)) heisCocycle heisEta 1
    ((isMomentMap_zeroAction_const (TauCeti.heisenberg ℝ) heisEta).comp
      (affineCoadjointStabilizer heisCocycle heisEta 1).incl)
    canonicalSymplecticForm_isSymplectic.isClosed
    (isMomentMap_zeroAction_const
      (TauCeti.heisenberg ℝ ⧸ (⊥ : LieIdeal ℝ (TauCeti.heisenberg ℝ))) 0)
    canonicalSymplecticForm_isSymplectic.isClosed
    (0, 0) (0, 0) (fun _ _ ↦ by simp) (fun _ ↦ by simp)

/-! ### Non-Vacuity Witnesses for `SemidirectReduction` -/

/-- Non-vacuity witness for `residualMomentMap_isMomentMap` on `(T^*\mathbb{R}, dq \wedge dp)`
and `TauCeti.heisenberg ℝ` with ideal `\bot` and nontrivial moment map `\mathrm{heisEta}`. -/
theorem residualMomentMap_isMomentMap_nonvacuous :
    let σtilde := canonicalSymplecticForm
    let σred := canonicalSymplecticForm
    let hIdeal : LieIdeal ℝ (TauCeti.heisenberg ℝ) := ⊥
    let a := zeroInfinitesimalAction (TauCeti.heisenberg ℝ)
    let ares := zeroInfinitesimalAction (TauCeti.heisenberg ℝ ⧸ hIdeal)
    let μtilde : ℝ × ℝ → Dual ℝ (TauCeti.heisenberg ℝ) := fun _ ↦ heisEta
    let μres : ℝ × ℝ → Dual ℝ (TauCeti.heisenberg ℝ ⧸ hIdeal) :=
      fun _ ↦ Submodule.liftQ hIdeal.toSubmodule heisEta bot_le
    let i : ℝ × ℝ → ℝ × ℝ := id
    let p : ℝ × ℝ → ℝ × ℝ := id
    σtilde.IsSymplectic ∧ σtilde.IsMomentMap a μtilde ∧
    SmoothForm.mpullback p contMDiff_id σred = SmoothForm.mpullback i contMDiff_id σtilde ∧
    (∀ (z : ℝ × ℝ) (x : TauCeti.heisenberg ℝ),
      μtilde (i z) x = μres (p z) (LieIdeal.mkQ hIdeal x)) ∧
    (∀ (x : TauCeti.heisenberg ℝ) (z : ℝ × ℝ), ∃ Y : TangentSpace 𝓘(ℝ, ℝ × ℝ) z,
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) i z Y = a x (i z) ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) p z Y = ares (LieIdeal.mkQ hIdeal x) (p z)) ∧
    (∀ z : ℝ × ℝ, Function.Surjective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) p z)) ∧
    (∀ q : ℝ × ℝ, ∃ z : ℝ × ℝ, p z = q) ∧
    σred.IsMomentMap ares μres ∧ μtilde (0, 0) (heisenbergZ ℝ) = 1 ∧ heisenbergZ ℝ ≠ 0 := by
  refine ⟨canonicalSymplecticForm_isSymplectic,
    isMomentMap_zeroAction_const (TauCeti.heisenberg ℝ) heisEta,
    rfl, fun _ _ ↦ rfl, fun _ _ ↦ ⟨0, by simp⟩,
    fun z w ↦ ⟨w, by simp⟩, fun q ↦ ⟨q, rfl⟩,
    residualMomentMap_isMomentMap (⊥ : LieIdeal ℝ (TauCeti.heisenberg ℝ))
      contMDiff_id contMDiff_id rfl
      (isMomentMap_zeroAction_const (TauCeti.heisenberg ℝ) heisEta)
      (fun _ ↦ contMDiff_const) (fun _ _ ↦ rfl)
      (fun _ _ ↦ ⟨0, by simp⟩) (fun z w ↦ ⟨w, by simp⟩) (fun q ↦ ⟨q, rfl⟩),
    heisEta_heisenbergZ, heisenbergZ_ne_zero⟩

/-- Non-vacuity witness for `residualCocycle_eq_stabCocycle_of_reductionDiagram` on
`(T^*\mathbb{R}, dq \wedge dp)` with `TauCeti.heisenberg ℝ`, `\gamma = 0`, `\eta = 0`, `a = 1`,
`\mathfrak{h} = \bot`, and nonzero generators `heisenbergX ℝ ≠ 0`, `heisenbergY ℝ ≠ 0`. -/
theorem residualCocycle_eq_stabCocycle_of_reductionDiagram_nonvacuous :
    let γ : twoCocycle ℝ (TauCeti.heisenberg ℝ) (TrivialLieModule ℝ (TauCeti.heisenberg ℝ) ℝ) := 0
    let η : Dual ℝ (TauCeti.heisenberg ℝ) := 0
    let a : ℝ := 1
    let hIdeal : LieIdeal ℝ (TauCeti.heisenberg ℝ) := ⊥
    let σ := canonicalSymplecticForm
    let σred := canonicalSymplecticForm
    let aM := zeroInfinitesimalAction (TauCeti.heisenberg ℝ)
    let ares := zeroInfinitesimalAction (TauCeti.heisenberg ℝ ⧸ hIdeal)
    let μ : ℝ × ℝ → Dual ℝ (TauCeti.heisenberg ℝ) := fun _ ↦ 0
    let μres : ℝ × ℝ → Dual ℝ (TauCeti.heisenberg ℝ ⧸ hIdeal) := fun _ ↦ 0
    let i : ℝ × ℝ → ℝ × ℝ := id
    let p : ℝ × ℝ → ℝ × ℝ := id
    let z₀ : ℝ × ℝ := (0, 0)
    let x₀ : affineCoadjointStabilizer γ η a := ⟨heisenbergX ℝ, mem_heisStabilizer_zero _⟩
    let y₀ : affineCoadjointStabilizer γ η a := ⟨heisenbergY ℝ, mem_heisStabilizer_zero _⟩
    σ.IsSymplectic ∧ σ.IsMomentMap aM μ ∧ σred.IsMomentMap ares μres ∧
    IsCompl (affineCoadjointStabilizer γ η a).toSubmodule hIdeal.toSubmodule ∧
    SmoothForm.mpullback p contMDiff_id σred = SmoothForm.mpullback i contMDiff_id σ ∧
    (∀ x : affineCoadjointStabilizer γ η a, ∃ Y : TangentSpace 𝓘(ℝ, ℝ × ℝ) z₀,
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) i z₀ Y = aM (x : TauCeti.heisenberg ℝ) (i z₀) ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) p z₀ Y =
          ares (LieIdeal.mkQ hIdeal (x : TauCeti.heisenberg ℝ)) (p z₀)) ∧
    (∀ z' : affineCoadjointStabilizer γ η a,
      μres (p z₀) (LieIdeal.mkQ hIdeal (z' : TauCeti.heisenberg ℝ)) =
        μ (i z₀) (z' : TauCeti.heisenberg ℝ) - η (z' : TauCeti.heisenberg ℝ)) ∧
    (∀ x y : affineCoadjointStabilizer γ η a, realTwoCochainEval γ.1 x y = 0) ∧
    heisenbergX ℝ ≠ 0 ∧ heisenbergY ℝ ≠ 0 ∧
    realTwoCochainEval (σred.momentCocycle ares μres (p z₀))
        (LieIdeal.mkQ hIdeal (x₀ : TauCeti.heisenberg ℝ))
        (LieIdeal.mkQ hIdeal (y₀ : TauCeti.heisenberg ℝ)) =
      realTwoCochainEval
        (σ.momentCocycle (aM.comp (affineCoadjointStabilizer γ η a).incl)
          (fun m' ↦ (μ m').comp (affineCoadjointStabilizer γ η a).incl.toLinearMap) (i z₀))
        x₀ y₀ := by
  refine ⟨canonicalSymplecticForm_isSymplectic,
    isMomentMap_zeroAction_const (TauCeti.heisenberg ℝ) 0,
    isMomentMap_zeroAction_const (TauCeti.heisenberg ℝ ⧸ (⊥ : LieIdeal ℝ (TauCeti.heisenberg ℝ))) 0,
    ?_, rfl, fun _ ↦ ⟨0, by simp⟩, fun _ ↦ by simp,
    fun _ _ ↦ by simp only [realTwoCochainEval_apply]; rfl,
    heisenbergX_ne_zero, heisenbergY_ne_zero,
    residualCocycle_eq_stabCocycle_of_reductionDiagram (⊥ : LieIdeal ℝ (TauCeti.heisenberg ℝ))
      0 0 1 contMDiff_id contMDiff_id rfl (0, 0)
      (fun _ ↦ ⟨0, ⟨by simp, by simp only [mfderiv_id, ContinuousLinearMap.coe_id', id_eq]; rfl⟩⟩)
      (fun _ ↦ by simp) (fun _ _ ↦ by simp only [realTwoCochainEval_apply]; rfl)
      ⟨heisenbergX ℝ, mem_heisStabilizer_zero _⟩
      ⟨heisenbergY ℝ, mem_heisStabilizer_zero _⟩⟩
  have htop : (affineCoadjointStabilizer
      (0 : twoCocycle ℝ (TauCeti.heisenberg ℝ) (TrivialLieModule ℝ (TauCeti.heisenberg ℝ) ℝ))
      (0 : Dual ℝ (TauCeti.heisenberg ℝ)) 1).toSubmodule = ⊤ :=
    eq_top_iff.2 fun v _ ↦ mem_heisStabilizer_zero v
  rw [htop]
  exact isCompl_top_bot

/-! ### Non-Degenerate `DiffBorelLieAlg` Witnesses for Section 2 Theorems -/

/-- Smooth `2\pi`-periodic cosine vector field `\cos(\theta)\partial_\theta` on `S^1`. -/
@[expose] noncomputable def witnessCosVect : LieAlgebra.Virasoro.SmoothCircleVect :=
  ⟨Real.cos, Real.contDiff_cos, Real.cos_periodic⟩

@[simp]
theorem witnessCosVect_apply (θ : ℝ) : witnessCosVect θ = Real.cos θ := rfl

/-- Smooth `2\pi`-periodic sine vector field `\sin(\theta)\partial_\theta` on `S^1`. -/
@[expose] noncomputable def witnessSinVect : LieAlgebra.Virasoro.SmoothCircleVect :=
  ⟨Real.sin, Real.contDiff_sin, Real.sin_periodic⟩

@[simp]
theorem witnessSinVect_apply (θ : ℝ) : witnessSinVect θ = Real.sin θ := rfl

private theorem bracket_witnessCosVect_witnessSinVect :
    ⁅witnessCosVect, witnessSinVect⁆ = constCircleVect 1 := by
  ext θ
  simp only [LieAlgebra.Virasoro.SmoothCircleVect.lie_apply, constCircleVect_apply]
  have hc : deriv (⇑witnessCosVect) θ = -Real.sin θ := (Real.hasDerivAt_cos θ).deriv
  have hs : deriv (⇑witnessSinVect) θ = Real.cos θ := (Real.hasDerivAt_sin θ).deriv
  rw [hc, hs]
  have h := Real.cos_sq_add_sin_sq θ
  change Real.cos θ * Real.cos θ - -Real.sin θ * Real.sin θ = 1
  rw [sq, sq] at h
  linarith

/-- Linear functional `u \mapsto \int_0^{2\pi} u_{\mathfrak{X}}(\theta)\,d\theta` on
`DiffBorelLieAlg`, vanishing on `loopBorelIdeal`. -/
@[expose] noncomputable def diffVectIntegral : Dual ℝ DiffBorelLieAlg where
  toFun u := circleIntegral u.right
  map_add' u v := by simp
  map_smul' r u := by simp

@[simp]
theorem diffVectIntegral_apply (u : DiffBorelLieAlg) :
    diffVectIntegral u = circleIntegral u.right := rfl

/-- Quotient functional induced by `diffVectIntegral` on `DiffBorelLieAlg ⧸ loopBorelIdeal`. -/
@[expose] noncomputable def diffVectQuotFunctional : Dual ℝ (DiffBorelLieAlg ⧸ loopBorelIdeal) :=
  Submodule.liftQ loopBorelIdeal.toSubmodule diffVectIntegral fun u hu ↦ by
    change u ∈ loopBorelIdeal at hu
    rw [mem_loopBorelIdeal_iff] at hu
    simp [hu]

@[simp]
theorem diffVectQuotFunctional_mk (u : DiffBorelLieAlg) :
    diffVectQuotFunctional (Submodule.Quotient.mk u) = circleIntegral u.right := rfl

/-- The Borel loop ideal `loopBorelIdeal` is nontrivial (`\mathfrak{h} \neq \bot`). -/
theorem loopBorelIdeal_ne_bot : loopBorelIdeal ≠ ⊥ := by
  intro hbot
  let u : DiffBorelLieAlg :=
    LieAlgebra.SemiDirectSum.inl vectFieldDerivation ⟨LoopBorelAlg.mkBorel 0 (constCircleVect 1)⟩
  have hu_mem : u ∈ loopBorelIdeal := by rw [mem_loopBorelIdeal_iff]; simp [u]
  have hu_bot : u ∈ (⊥ : LieIdeal ℝ DiffBorelLieAlg) := by rw [← hbot]; exact hu_mem
  have hu0 : u = 0 := (Submodule.mem_bot ℝ).1 hu_bot
  have h0 := congrArg (fun w : DiffBorelLieAlg ↦ LoopBorelAlg.upper w.left.unop 0) hu0
  simp [u] at h0

private theorem circleIntegral_constCircleVect_one :
    circleIntegral (constCircleVect 1) = 2 * Real.pi := by
  rw [circleIntegral_def]
  simp [constCircleVect_apply]

/-- The functional `borelEta` on `DiffBorelLieAlg` is nonzero (`\eta \neq 0`). -/
theorem borelEta_ne_zero : borelEta ≠ 0 := by
  intro hzero
  let u : DiffBorelLieAlg :=
    LieAlgebra.SemiDirectSum.inl vectFieldDerivation ⟨LoopBorelAlg.mkBorel 0 (constCircleVect 1)⟩
  have hu : borelEta u = 0 := LinearMap.congr_fun hzero u
  have hcalc : borelEta u = 2 * Real.pi := by
    simpa [u, borelEta_apply] using circleIntegral_constCircleVect_one
  rw [hcalc] at hu
  exact Real.pi_ne_zero (by linarith)

/-- The central extension `2`-cocycle `combinedCocycle 4 1 1` on `DiffBorelLieAlg` is nonzero. -/
theorem combinedCocycle_witness_ne_zero : combinedCocycle 4 1 1 ≠ 0 := by
  intro hzero
  have hcob : ∃ β : Dual ℝ DiffBorelLieAlg, ∀ u v : DiffBorelLieAlg,
      realTwoCochainEval (combinedCocycle 4 1 1).1 u v = β ⁅u, v⁆ := by
    refine ⟨0, fun u v ↦ ?_⟩
    rw [hzero]
    change TrivialLieModule.equiv ℝ DiffBorelLieAlg ℝ
      ((0 : twoCochain ℝ DiffBorelLieAlg (TrivialLieModule ℝ DiffBorelLieAlg ℝ)).1 u v) = 0
    simp
  obtain ⟨h1, _, _⟩ := (combinedCocycle_coboundary_iff_zero 4 1 1).1 hcob
  norm_num at h1

/-- Non-degenerate witness on `DiffBorelLieAlg` for `stabilizerQuotientLieEquiv` and
`kksSymplecticForm_orbitEquiv` (Proposition 1) with `\mathfrak{h} =
\mathrm{loopBorelIdeal} \neq \bot`, `\gamma = \mathrm{combinedCocycle}\,4\,1\,1 \neq 0`,
`\eta = \mathrm{borelEta} \neq 0`, `a = 1`, and `LambdaConsistency 4 1 1`. -/
theorem diffBorel_kksSymplecticForm_orbitEquiv_nonvacuous :
    let γ := combinedCocycle 4 1 1
    let η := borelEta
    let a : ℝ := 1
    let 𝔥 := loopBorelIdeal
    let γh : twoCocycle ℝ 𝔥 (TrivialLieModule ℝ 𝔥 ℝ) := pullbackTwoCocycle 𝔥.incl γ
    let stab := affineCoadjointStabilizer γ η a
    let hcompl : IsCompl stab.toSubmodule 𝔥.toSubmodule :=
      stabilizerSubalgebra_isCompl_loopBorelIdeal lambdaConsistency_witness
    let hres : CocycleRestrictsTo 𝔥 γ γh :=
      fun x y ↦ (pullbackTwoCocycle_apply 𝔥.incl γ x y).symm
    𝔥 ≠ ⊥ ∧ γ ≠ 0 ∧ η ≠ 0 ∧ a ≠ 0 ∧ LambdaConsistency 4 1 1 ∧
    IsCompl stab.toSubmodule 𝔥.toSubmodule ∧ CocycleRestrictsTo 𝔥 γ γh ∧
    Function.Bijective (stabilizerQuotientLieEquiv 𝔥 stab hcompl) ∧
    SymplecticForm.IsSymplectomorphism
      ((extendedFunctional γh (η.comp 𝔥.toSubmodule.subtype) a).kksSymplecticForm.transport
        (subalgebraOrbitTangentModelEquiv 𝔥 γ γh η a hcompl hres).symm)
      (extendedFunctional γ η a).kksSymplecticForm
      (orbitTangentModelEquiv 𝔥 γ η a hcompl) :=
  ⟨loopBorelIdeal_ne_bot, combinedCocycle_witness_ne_zero, borelEta_ne_zero, one_ne_zero,
    lambdaConsistency_witness,
    stabilizerSubalgebra_isCompl_loopBorelIdeal lambdaConsistency_witness,
    fun x y ↦ (pullbackTwoCocycle_apply loopBorelIdeal.incl (combinedCocycle 4 1 1) x y).symm,
    (stabilizerQuotientLieEquiv loopBorelIdeal
      (affineCoadjointStabilizer (combinedCocycle 4 1 1) borelEta 1)
      (stabilizerSubalgebra_isCompl_loopBorelIdeal lambdaConsistency_witness)).bijective,
    kksSymplecticForm_orbitEquiv loopBorelIdeal (combinedCocycle 4 1 1)
      (pullbackTwoCocycle loopBorelIdeal.incl (combinedCocycle 4 1 1)) borelEta 1
      (stabilizerSubalgebra_isCompl_loopBorelIdeal lambdaConsistency_witness)
      (fun x y ↦ (pullbackTwoCocycle_apply loopBorelIdeal.incl (combinedCocycle 4 1 1) x y).symm)⟩

/-- Non-degenerate witness on `DiffBorelLieAlg` and `(T^*\mathbb{R}, dq \wedge dp)` for
`residualMomentMap_isMomentMap` and `residualCocycle_eq_stabCocycle_of_reductionDiagram`
(Theorem 1) with `\mathfrak{h} = \mathrm{loopBorelIdeal} \neq \bot`,
`\gamma = \mathrm{combinedCocycle}\,4\,1\,1 \neq 0`, `\eta = \mathrm{borelEta} \neq 0`, `a = 1`,
`canonicalSymplecticForm.IsSymplectic`, nonzero moment maps `μ` and `μres`, and nonzero
stabilizer elements `stabilizerElement 4 1 1 witnessCosVect` and
`stabilizerElement 4 1 1 witnessSinVect` with nonzero moment cocycle value `-(2 * Real.pi)`. -/
theorem diffBorel_mainTh_reductionDiagram_nonvacuous :
    let γ := combinedCocycle 4 1 1
    let η := borelEta
    let a : ℝ := 1
    let hIdeal := loopBorelIdeal
    let σ := canonicalSymplecticForm
    let σred := canonicalSymplecticForm
    let aM := zeroInfinitesimalAction DiffBorelLieAlg
    let ares := zeroInfinitesimalAction (DiffBorelLieAlg ⧸ hIdeal)
    let μ : ℝ × ℝ → Dual ℝ DiffBorelLieAlg := fun _ ↦ η + diffVectIntegral
    let μres : ℝ × ℝ → Dual ℝ (DiffBorelLieAlg ⧸ hIdeal) := fun _ ↦ diffVectQuotFunctional
    let x₀ : affineCoadjointStabilizer γ η a :=
      ⟨stabilizerElement 4 1 1 witnessCosVect,
        stabilizerElement_mem_stabilizer lambdaConsistency_witness witnessCosVect⟩
    let y₀ : affineCoadjointStabilizer γ η a :=
      ⟨stabilizerElement 4 1 1 witnessSinVect,
        stabilizerElement_mem_stabilizer lambdaConsistency_witness witnessSinVect⟩
    hIdeal ≠ ⊥ ∧ γ ≠ 0 ∧ η ≠ 0 ∧ a ≠ 0 ∧
    σ.IsSymplectic ∧ σ.IsMomentMap aM μ ∧ σred.IsMomentMap ares μres ∧
    IsCompl (affineCoadjointStabilizer γ η a).toSubmodule hIdeal.toSubmodule ∧
    SmoothForm.mpullback id contMDiff_id σred = SmoothForm.mpullback id contMDiff_id σ ∧
    (∀ x : affineCoadjointStabilizer γ η a, ∃ Y : TangentSpace 𝓘(ℝ, ℝ × ℝ) (0, 0),
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) id (0, 0) Y = aM (x : DiffBorelLieAlg) (0, 0) ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) id (0, 0) Y =
          ares (LieIdeal.mkQ hIdeal (x : DiffBorelLieAlg)) (0, 0)) ∧
    (∀ z' : affineCoadjointStabilizer γ η a,
      μres (0, 0) (LieIdeal.mkQ hIdeal (z' : DiffBorelLieAlg)) =
        μ (0, 0) (z' : DiffBorelLieAlg) - η (z' : DiffBorelLieAlg)) ∧
    (∀ x y : affineCoadjointStabilizer γ η a, realTwoCochainEval γ.1 x y = 0) ∧
    (x₀ : DiffBorelLieAlg) ≠ 0 ∧ (y₀ : DiffBorelLieAlg) ≠ 0 ∧
    realTwoCochainEval (σred.momentCocycle ares μres (0, 0))
        (LieIdeal.mkQ hIdeal (x₀ : DiffBorelLieAlg))
        (LieIdeal.mkQ hIdeal (y₀ : DiffBorelLieAlg)) = -(2 * Real.pi) ∧
    realTwoCochainEval (σred.momentCocycle ares μres (0, 0))
        (LieIdeal.mkQ hIdeal (x₀ : DiffBorelLieAlg))
        (LieIdeal.mkQ hIdeal (y₀ : DiffBorelLieAlg)) =
      realTwoCochainEval
        (σ.momentCocycle (aM.comp (affineCoadjointStabilizer γ η a).incl)
          (fun m' ↦ (μ m').comp (affineCoadjointStabilizer γ η a).incl.toLinearMap) (0, 0))
        x₀ y₀ := by
  have hvanish : ∀ x y : affineCoadjointStabilizer (combinedCocycle 4 1 1) borelEta 1,
      realTwoCochainEval (combinedCocycle 4 1 1).1 x y = 0 := fun x y ↦ by
    rw [(mem_stabilizer_iff_eq_stabilizerElement lambdaConsistency_witness x.1).1 x.2,
      (mem_stabilizer_iff_eq_stabilizerElement lambdaConsistency_witness y.1).1 y.2]
    exact combinedCocycle_eq_zero_on_stabilizer lambdaConsistency_witness x.1.right y.1.right
  have hcoc_val : realTwoCochainEval
      (canonicalSymplecticForm.momentCocycle
        (zeroInfinitesimalAction (DiffBorelLieAlg ⧸ loopBorelIdeal))
        (fun _ : ℝ × ℝ ↦ diffVectQuotFunctional) (0, 0))
      (LieIdeal.mkQ loopBorelIdeal (stabilizerElement 4 1 1 witnessCosVect))
      (LieIdeal.mkQ loopBorelIdeal (stabilizerElement 4 1 1 witnessSinVect)) = -(2 * Real.pi) := by
    rw [realTwoCochainEval_apply, SmoothTwoForm.momentCocycle_apply,
      LinearEquiv.apply_symm_apply, zeroInfinitesimalAction_apply, zeroInfinitesimalAction_apply,
      SmoothBundleForm.eval₂_self, zero_sub]
    change -diffVectQuotFunctional (LieIdeal.mkQ loopBorelIdeal
      ⁅stabilizerElement 4 1 1 witnessCosVect, stabilizerElement 4 1 1 witnessSinVect⁆) = _
    rw [LieIdeal.mkQ_apply, diffVectQuotFunctional_mk, diffBorelLieAlg_bracket_right,
      stabilizerElement_right, stabilizerElement_right, bracket_witnessCosVect_witnessSinVect,
      circleIntegral_constCircleVect_one]
  exact ⟨loopBorelIdeal_ne_bot, combinedCocycle_witness_ne_zero, borelEta_ne_zero, one_ne_zero,
    canonicalSymplecticForm_isSymplectic,
    isMomentMap_zeroAction_const DiffBorelLieAlg (borelEta + diffVectIntegral),
    residualMomentMap_isMomentMap loopBorelIdeal (σtilde := canonicalSymplecticForm)
      (σred := canonicalSymplecticForm) (a := zeroInfinitesimalAction DiffBorelLieAlg)
      (μtilde := fun _ ↦ diffVectIntegral)
      (ares := zeroInfinitesimalAction (DiffBorelLieAlg ⧸ loopBorelIdeal))
      (μres := fun _ ↦ diffVectQuotFunctional) contMDiff_id contMDiff_id rfl
      (isMomentMap_zeroAction_const DiffBorelLieAlg diffVectIntegral)
      (fun _ ↦ contMDiff_const) (fun _ _ ↦ rfl)
      (fun _ _ ↦ ⟨0, ⟨by simp, by simp⟩⟩) (fun _ w ↦ ⟨w, by simp⟩) (fun q ↦ ⟨q, rfl⟩),
    stabilizerSubalgebra_isCompl_loopBorelIdeal lambdaConsistency_witness,
    rfl, fun _ ↦ ⟨0, by simp⟩, fun _ ↦ by simp, hvanish,
    fun h ↦ by simpa [witnessCosVect] using congrArg (fun w : DiffBorelLieAlg ↦ w.right 0) h,
    fun h ↦ by
      simpa [witnessSinVect] using congrArg (fun w : DiffBorelLieAlg ↦ w.right (Real.pi / 2)) h,
    hcoc_val,
    residualCocycle_eq_stabCocycle_of_reductionDiagram loopBorelIdeal (combinedCocycle 4 1 1)
      borelEta 1 contMDiff_id contMDiff_id rfl (0, 0)
      (fun _ ↦ ⟨0, ⟨by simp, by simp only [mfderiv_id, ContinuousLinearMap.coe_id', id_eq]; rfl⟩⟩)
      (fun _ ↦ by simp) hvanish _ _⟩

/-! ### Counterexample to Literal Additive Sign and Unit Factor in Section 3.1.3 -/

private lemma derivVect_witnessCosVect :
    LieAlgebra.Virasoro.SmoothCircleVect.derivVect witnessCosVect = -witnessSinVect := by
  ext θ
  simp [LieAlgebra.Virasoro.SmoothCircleVect.derivVect_apply, witnessCosVect, witnessSinVect]

private lemma derivVect_witnessSinVect :
    LieAlgebra.Virasoro.SmoothCircleVect.derivVect witnessSinVect = witnessCosVect := by
  ext θ
  simp [LieAlgebra.Virasoro.SmoothCircleVect.derivVect_apply, witnessCosVect, witnessSinVect]

private lemma circleIntegral_cos_sq_add_sin_sq :
    circleIntegral (LieAlgebra.Virasoro.SmoothCircleVect.mulVect witnessCosVect witnessCosVect +
      LieAlgebra.Virasoro.SmoothCircleVect.mulVect witnessSinVect witnessSinVect) =
      2 * Real.pi := by
  have h1 : LieAlgebra.Virasoro.SmoothCircleVect.mulVect witnessCosVect witnessCosVect +
      LieAlgebra.Virasoro.SmoothCircleVect.mulVect witnessSinVect witnessSinVect =
      constCircleVect 1 := by
    ext θ
    have h := Real.cos_sq_add_sin_sq θ
    simp only [LieAlgebra.Virasoro.SmoothCircleVect.add_apply,
      LieAlgebra.Virasoro.SmoothCircleVect.mulVect_apply, witnessCosVect_apply,
      witnessSinVect_apply, constCircleVect_apply]
    rw [sq, sq] at h
    exact h
  rw [h1, circleIntegral_constCircleVect_one]

/-- **Counterexample to the literal additive `r_f + N_f` formula and `1`-vs-`1/4` factor in
Section 3.1.3 (`3.1.3_Stab.tex`, Eqs. (3.21)–(3.23))**: on the Hill operator
`A = hillOperator 0 \in \mu_{loop}^{-1}(\eta)` with parameters `(l₁, l₂, l₃, a) = (4, 1, 1, 1)`
satisfying `LambdaConsistency 4 1 1` and vector fields `witnessCosVect`, `witnessSinVect`, the
literal additive formula `(r_f + N_f, combinedSl2Momentum)` differs from both `(1 / 4) * c_3`
and `c_3` by the nonzero remainder `2 * tracePairing (lowerPart A) [N_f, N_g] = 6\pi`. -/
theorem loopSl2_literal_additive_ne_gelfandFuchs :
    let A := hillOperator 0
    let f := witnessCosVect
    let g := witnessSinVect
    let r_f := -LoopSl2Alg.funMul f A
    let r_g := -LoopSl2Alg.funMul g A
    let u := stabilizerElement 4 1 1 f
    let v := stabilizerElement 4 1 1 g
    let Nf := ofLoopBorel u.left.unop
    let Ng := ofLoopBorel v.left.unop
    let val := (LoopSl2Alg.tracePairing A ⁅r_f + Nf, r_g + Ng⁆ +
        LoopSl2Alg.loopSl2Cocycle (r_f + Nf) (r_g + Ng)) -
      combinedSl2Momentum A ⁅u, v⁆
    LambdaConsistency 4 1 1 ∧
      IsInfinitesimalLift A r_f f ∧ IsInfinitesimalLift A r_g g ∧
      (∀ b : LoopBorelAlg, loopBorelMomentum A b =
        borelEta (LieAlgebra.SemiDirectSum.inl vectFieldDerivation ⟨b⟩)) ∧
      2 * LoopSl2Alg.tracePairing (LoopSl2Alg.lowerPart A) ⁅Nf, Ng⁆ = 6 * Real.pi ∧
      val ≠ (1 / 4 : ℝ) * realTwoCochainEval gelfandFuchsCocycle.1 u v ∧
      val ≠ realTwoCochainEval gelfandFuchsCocycle.1 u v := by
  intro A f g r_f r_g u v Nf Ng val
  have hf : IsInfinitesimalLift A r_f f := isInfinitesimalLift_neg_funMul A f
  have hg : IsInfinitesimalLift A r_g g := isInfinitesimalLift_neg_funMul A g
  have hfib : ∀ b : LoopBorelAlg, loopBorelMomentum A b =
      borelEta (LieAlgebra.SemiDirectSum.inl vectFieldDerivation ⟨b⟩) :=
    hillOperator_mem_loopBorelMomentum_fiber 0
  have hNfNg : LoopSl2Alg.tracePairing (LoopSl2Alg.lowerPart A) ⁅Nf, Ng⁆ = 3 * Real.pi := by
    have hl : LoopSl2Alg.lower (LoopSl2Alg.lowerPart A) = constCircleVect 1 := by
      simp [A]
    have hu : LoopSl2Alg.upper ⁅Nf, Ng⁆ =
        (3 / 2 : ℝ) •
          (LieAlgebra.Virasoro.SmoothCircleVect.mulVect witnessCosVect witnessCosVect +
            LieAlgebra.Virasoro.SmoothCircleVect.mulVect witnessSinVect witnessSinVect) := by
      ext θ
      simp only [Nf, Ng, u, v, f, g, LoopSl2Alg.bracket_upper, ofLoopBorel_diag,
        ofLoopBorel_upper, stabilizerElement_left_unop, stabilizerLoopLift_diag,
        stabilizerLoopLift_upper, derivVect_witnessCosVect, derivVect_witnessSinVect, map_neg,
        LieAlgebra.Virasoro.SmoothCircleVect.smul_apply,
        LieAlgebra.Virasoro.SmoothCircleVect.sub_apply,
        LieAlgebra.Virasoro.SmoothCircleVect.mulVect_apply,
        LieAlgebra.Virasoro.SmoothCircleVect.neg_apply,
        LieAlgebra.Virasoro.SmoothCircleVect.add_apply]
      ring
    rw [LoopSl2Alg.tracePairing_eq_entries]
    have hdiag0 : LoopSl2Alg.diag (LoopSl2Alg.lowerPart A) = 0 := by simp [A]
    have hupper0 : LoopSl2Alg.upper (LoopSl2Alg.lowerPart A) = 0 := by simp [A]
    rw [hdiag0, hupper0, hl]
    simp only [zero_mulVect, smul_zero, zero_add, add_zero]
    have hmul1 : LieAlgebra.Virasoro.SmoothCircleVect.mulVect (constCircleVect 1)
        (LoopSl2Alg.upper ⁅Nf, Ng⁆) = LoopSl2Alg.upper ⁅Nf, Ng⁆ := by
      ext θ
      simp
    rw [hmul1, hu, circleIntegral_smul, circleIntegral_cos_sq_add_sin_sq]
    ring
  have hadd := loopSl2_stabilizerCocycle_add_eq hf hg 4 1 1
  dsimp only at hadd
  have hval : val = (1 / 4 : ℝ) * realTwoCochainEval gelfandFuchsCocycle.1 u v + 6 * Real.pi := by
    linarith [hadd, hNfNg]
  have hgf : realTwoCochainEval gelfandFuchsCocycle.1 u v = -(2 * Real.pi) := by
    have hq := quarter_gelfandFuchsCocycle_eq_integral 4 1 1 f g
    have hint : circleIntegral (LieAlgebra.Virasoro.SmoothCircleVect.mulVect
        (LieAlgebra.Virasoro.SmoothCircleVect.derivVect
          (LieAlgebra.Virasoro.SmoothCircleVect.derivVect f))
        (LieAlgebra.Virasoro.SmoothCircleVect.derivVect g)) = -Real.pi := by
      have hid : LieAlgebra.Virasoro.SmoothCircleVect.mulVect
          (LieAlgebra.Virasoro.SmoothCircleVect.derivVect
            (LieAlgebra.Virasoro.SmoothCircleVect.derivVect f))
          (LieAlgebra.Virasoro.SmoothCircleVect.derivVect g) =
          -(LieAlgebra.Virasoro.SmoothCircleVect.mulVect witnessCosVect witnessCosVect) := by
        ext θ
        simp [f, g, derivVect_witnessCosVect, derivVect_witnessSinVect]
      have hcos_sin : circleIntegral
          (LieAlgebra.Virasoro.SmoothCircleVect.mulVect witnessCosVect witnessCosVect) =
          Real.pi := by
        have hsin_eq : circleIntegral
            (LieAlgebra.Virasoro.SmoothCircleVect.mulVect witnessSinVect witnessSinVect) =
            circleIntegral
              (LieAlgebra.Virasoro.SmoothCircleVect.mulVect witnessCosVect witnessCosVect) := by
          have hibp := circleIntegral_mulVect_derivVect witnessCosVect witnessSinVect
          rw [derivVect_witnessCosVect, derivVect_witnessSinVect, neg_mulVect,
            circleIntegral_neg] at hibp
          linarith
        have hsum := circleIntegral_cos_sq_add_sin_sq
        rw [circleIntegral_add] at hsum
        linarith
      rw [hid, circleIntegral_neg, hcos_sin]
    change (1 / 4 : ℝ) * realTwoCochainEval gelfandFuchsCocycle.1 u v = _ at hq
    rw [hint] at hq
    linarith
  refine ⟨lambdaConsistency_witness, hf, hg, hfib, by linarith, ?_, ?_⟩
  · rw [hval]
    intro h
    exact Real.pi_ne_zero (by linarith)
  · rw [hval, hgf]
    intro h
    exact Real.pi_ne_zero (by linarith)

/-! ### Non-Vacuity Witness for `CoadjointOrbitSymplectic` (Proposition 1, `SympOfOrbs`) -/

/-- Ambient endomorphism algebra `\mathrm{End}_{\mathbb{R}}(\mathbb{R}^2)` for the
`GL_2(\mathbb{R})` smooth coadjoint-orbit witness. -/
abbrev GL2End : Type := (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)

/-- Real general linear group `GL_2(\mathbb{R})` as the Lie group of units of `GL2End`. -/
abbrev GL2Group : Type := GL2Endˣ

/-- Nilpotent upper-triangular generator `E_{0,1}` in `\mathfrak{gl}_2(\mathbb{R})`. -/
@[expose] noncomputable def gl2E01 : GL2End :=
  { toLinearMap :=
      { toFun := fun v ↦ ![v 1, 0]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp }
    cont := by fun_prop }

/-- Nilpotent lower-triangular generator `E_{1,0}` in `\mathfrak{gl}_2(\mathbb{R})`. -/
@[expose] noncomputable def gl2E10 : GL2End :=
  { toLinearMap :=
      { toFun := fun v ↦ ![0, v 0]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp }
    cont := by fun_prop }

section GL2Witness

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- The coadjoint covector `\eta(A) = A_{0,0}` on `\mathfrak{gl}_2(\mathbb{R})`. -/
@[expose] noncomputable def gl2Eta : Dual ℝ (GroupLieAlgebra 𝓘(ℝ, GL2End) GL2Group) where
  toFun A := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (1 : GL2End) A) ![1, 0] 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Smooth group inclusion `h \mapsto (h, 1)` of `GL_2(\mathbb{R})` into
`GL_2(\mathbb{R}) \times GL_2(\mathbb{R})`. -/
@[expose] noncomputable def gl2Inl :
    ContMDiffMonoidMorphism 𝓘(ℝ, GL2End) (𝓘(ℝ, GL2End).prod 𝓘(ℝ, GL2End)) ∞
      GL2Group (GL2Group × GL2Group) where
  toMonoidHom := MonoidHom.inl GL2Group GL2Group
  contMDiff_toFun := contMDiff_id.prodMk contMDiff_const

private noncomputable def gl2Inr :
    ContMDiffMonoidMorphism 𝓘(ℝ, GL2End) (𝓘(ℝ, GL2End).prod 𝓘(ℝ, GL2End)) ∞
      GL2Group (GL2Group × GL2Group) where
  toMonoidHom := MonoidHom.inr GL2Group GL2Group
  contMDiff_toFun := contMDiff_const.prodMk contMDiff_id

private lemma gl2Eta_bracket_eq_one :
    let X : GroupLieAlgebra 𝓘(ℝ, GL2End) GL2Group :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (1 : GL2End)).symm gl2E01
    let Y : GroupLieAlgebra 𝓘(ℝ, GL2End) GL2Group :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (1 : GL2End)).symm gl2E10
    gl2Eta ⁅X, Y⁆ = 1 := by
  intro X Y
  have hX : X = (show GroupLieAlgebra 𝓘(ℝ, GL2End) GL2Group from gl2E01) :=
    NormedSpace.fromTangentSpace_symm_apply (𝕜 := ℝ) (1 : GL2End) gl2E01
  have hY : Y = (show GroupLieAlgebra 𝓘(ℝ, GL2End) GL2Group from gl2E10) :=
    NormedSpace.fromTangentSpace_symm_apply (𝕜 := ℝ) (1 : GL2End) gl2E10
  have h0 := TauCeti.Lie.groupLieAlgebra_units_ad_apply (R := GL2End) gl2E01 gl2E10
  change (show GL2End from LieAlgebra.ad ℝ (GroupLieAlgebra 𝓘(ℝ, GL2End) GL2Group)
      (show GroupLieAlgebra 𝓘(ℝ, GL2End) GL2Group from gl2E01)
      (show GroupLieAlgebra 𝓘(ℝ, GL2End) GL2Group from gl2E10)) =
    gl2E01 * gl2E10 - gl2E10 * gl2E01 at h0
  conv_lhs at h0 => rw [← hX, ← hY, LieAlgebra.ad_apply]
  have heval : gl2Eta ⁅X, Y⁆ =
      (show GL2End from (⁅X, Y⁆ : GroupLieAlgebra 𝓘(ℝ, GL2End) GL2Group)) ![1, 0] 0 := rfl
  rw [heval, h0]
  simp [gl2E01, gl2E10]

private noncomputable def gl2NuG :
    Dual ℝ (GroupLieAlgebra (𝓘(ℝ, GL2End).prod 𝓘(ℝ, GL2End)) (GL2Group × GL2Group)) :=
  TauCeti.Lie.groupLieAlgebraDualProdDualEquivDual ℝ
    𝓘(ℝ, GL2End) GL2Group 𝓘(ℝ, GL2End) GL2Group (gl2Eta, 0)

private lemma gl2_hν (y : GroupLieAlgebra 𝓘(ℝ, GL2End) GL2Group) :
    gl2Eta y = gl2NuG (gl2Inl.groupLieAlgebraLieHom y) := by
  rw [ContMDiffMonoidMorphism.coe_groupLieAlgebraLieHom, gl2NuG]
  change gl2Eta y =
    ((TauCeti.Lie.groupLieAlgebraDualProdDualEquivDual ℝ
        𝓘(ℝ, GL2End) GL2Group 𝓘(ℝ, GL2End) GL2Group (gl2Eta, 0)) ∘ₗ
      ((MonoidHom.inl GL2Group GL2Group).groupLieAlgebraMap
        𝓘(ℝ, GL2End) (𝓘(ℝ, GL2End).prod 𝓘(ℝ, GL2End))).toLinearMap) y
  rw [TauCeti.Lie.groupLieAlgebraDualProdDualEquivDual_comp_groupLieAlgebraMap_inl]

private lemma gl2_hfac (g : GL2Group × GL2Group) :
    ∃ (h : GL2Group) (s : GL2Group × GL2Group),
      s ∈ (TauCeti.Lie.coadjointRepresentation ℝ
          (𝓘(ℝ, GL2End).prod 𝓘(ℝ, GL2End)) (GL2Group × GL2Group)).stabilizer gl2NuG ∧
      g = gl2Inl h * s := by
  refine ⟨g.1, (1, g.2), ?_, ?_⟩
  · rw [gl2NuG, TauCeti.Lie.stabilizer_coadjointRepresentation_groupLieAlgebraDualProdDualEquivDual]
    refine ⟨Subgroup.one_mem _, ?_⟩
    change TauCeti.Lie.coadjointRepresentation ℝ 𝓘(ℝ, GL2End) GL2Group g.2 0 = 0
    simp
  · have hinl : gl2Inl g.1 = (g.1, 1) := rfl
    rw [hinl]
    exact Prod.ext (mul_one g.1).symm (one_mul g.2).symm

private lemma gl2_hstab (h : GL2Group) :
    gl2Inl h ∈ (TauCeti.Lie.coadjointRepresentation ℝ
        (𝓘(ℝ, GL2End).prod 𝓘(ℝ, GL2End)) (GL2Group × GL2Group)).stabilizer gl2NuG ↔
      h ∈ (TauCeti.Lie.coadjointRepresentation ℝ 𝓘(ℝ, GL2End) GL2Group).stabilizer gl2Eta := by
  rw [gl2NuG, TauCeti.Lie.stabilizer_coadjointRepresentation_groupLieAlgebraDualProdDualEquivDual]
  refine ⟨fun hh ↦ hh.1, fun hh ↦ ⟨hh, ?_⟩⟩
  change TauCeti.Lie.coadjointRepresentation ℝ 𝓘(ℝ, GL2End) GL2Group (gl2Inl h).2 0 = 0
  simp

private lemma gl2Inr_coadjoint_apply (h₂ : GL2Group)
    (w : GroupLieAlgebra (𝓘(ℝ, GL2End).prod 𝓘(ℝ, GL2End)) (GL2Group × GL2Group)) :
    TauCeti.Lie.coadjointRepresentation ℝ (𝓘(ℝ, GL2End).prod 𝓘(ℝ, GL2End))
      (GL2Group × GL2Group) (gl2Inr h₂) gl2NuG w = gl2NuG w := by
  have hinr : gl2Inr h₂ = (1, h₂) := rfl
  rw [hinr, gl2NuG, TauCeti.Lie.coadjointRepresentation_groupLieAlgebraDualProdDualEquivDual]
  simp only [map_one, one_apply_eq_self, map_zero]

private lemma gl2Inr_mem_lieAnnihilator (z : GroupLieAlgebra 𝓘(ℝ, GL2End) GL2Group) :
    gl2Inr.groupLieAlgebraLieHom z ∈
      lieAnnihilator ℝ
        (GroupLieAlgebra (𝓘(ℝ, GL2End).prod 𝓘(ℝ, GL2End)) (GL2Group × GL2Group))
        gl2NuG := by
  rw [mem_lieAnnihilator]
  ext w
  simp only [Module.Dual.lie_apply, LinearMap.zero_apply, neg_eq_zero]
  let φ : (GL2Group × GL2Group) → ℝ := fun g ↦
    TauCeti.Lie.coadjointRepresentation ℝ (𝓘(ℝ, GL2End).prod 𝓘(ℝ, GL2End))
      (GL2Group × GL2Group) g gl2NuG w
  have hconst : φ ∘ gl2Inr = fun _ : GL2Group ↦ gl2NuG w :=
    funext fun h₂ ↦ gl2Inr_coadjoint_apply h₂ w
  have hdiff : MDifferentiableAt (𝓘(ℝ, GL2End).prod 𝓘(ℝ, GL2End)) 𝓘(ℝ) φ (gl2Inr 1) :=
    (TauCeti.Lie.contMDiff_coadjointRepresentation_apply gl2NuG w).mdifferentiable (by simp) 1
  have hcomp := ContinuousLinearMap.ext_iff.1
    (mfderiv_comp (I := 𝓘(ℝ, GL2End)) (I' := 𝓘(ℝ, GL2End).prod 𝓘(ℝ, GL2End)) (I'' := 𝓘(ℝ))
      (x := (1 : GL2Group)) hdiff (gl2Inr.contMDiff_toFun.mdifferentiable (by simp) 1))
    z
  have hlhs : mfderiv 𝓘(ℝ, GL2End) 𝓘(ℝ) (φ ∘ gl2Inr) 1 z = 0 := by
    rw [hconst]
    exact ContinuousLinearMap.ext_iff.1
      (mfderiv_const (I := 𝓘(ℝ, GL2End)) (I' := 𝓘(ℝ))) z
  have hmv := TauCeti.Lie.mvfderiv_coadjointRepresentation_apply_one gl2NuG w
    (gl2Inr.groupLieAlgebraLieHom z)
  rw [mvfderiv_apply_eq_mfderiv_apply] at hmv
  have h0 : mfderiv (𝓘(ℝ, GL2End).prod 𝓘(ℝ, GL2End)) 𝓘(ℝ) φ 1
      (gl2Inr.groupLieAlgebraLieHom z) = 0 := by
    have hdz : mfderiv 𝓘(ℝ, GL2End) (𝓘(ℝ, GL2End).prod 𝓘(ℝ, GL2End)) gl2Inr 1 z =
        gl2Inr.groupLieAlgebraLieHom z := by
      rw [ContMDiffMonoidMorphism.coe_groupLieAlgebraLieHom, MonoidHom.groupLieAlgebraMap_apply]
      rfl
    exact (congrArg (mfderiv (𝓘(ℝ, GL2End).prod 𝓘(ℝ, GL2End)) 𝓘(ℝ) φ 1) hdz.symm).trans
      (hcomp.symm.trans hlhs)
  rw [← neg_eq_zero, ← map_neg, lie_skew]
  exact hmv.symm.trans h0

private lemma gl2_hcompl
    (ξ : GroupLieAlgebra (𝓘(ℝ, GL2End).prod 𝓘(ℝ, GL2End)) (GL2Group × GL2Group)) :
    ∃ (y : GroupLieAlgebra 𝓘(ℝ, GL2End) GL2Group)
      (s : GroupLieAlgebra (𝓘(ℝ, GL2End).prod 𝓘(ℝ, GL2End)) (GL2Group × GL2Group)),
      s ∈ lieAnnihilator ℝ
          (GroupLieAlgebra (𝓘(ℝ, GL2End).prod 𝓘(ℝ, GL2End)) (GL2Group × GL2Group)) gl2NuG ∧
      ξ = gl2Inl.groupLieAlgebraLieHom y + s := by
  refine ⟨(MonoidHom.fst GL2Group GL2Group).groupLieAlgebraMap
      (𝓘(ℝ, GL2End).prod 𝓘(ℝ, GL2End)) 𝓘(ℝ, GL2End) ξ,
    gl2Inr.groupLieAlgebraLieHom
      ((MonoidHom.snd GL2Group GL2Group).groupLieAlgebraMap
        (𝓘(ℝ, GL2End).prod 𝓘(ℝ, GL2End)) 𝓘(ℝ, GL2End) ξ),
    gl2Inr_mem_lieAnnihilator _, ?_⟩
  have hinl : gl2Inl.toMonoidHom = MonoidHom.inl GL2Group GL2Group := rfl
  have hinr : gl2Inr.toMonoidHom = MonoidHom.inr GL2Group GL2Group := rfl
  rw [ContMDiffMonoidMorphism.coe_groupLieAlgebraLieHom,
    ContMDiffMonoidMorphism.coe_groupLieAlgebraLieHom, hinl, hinr]
  simp

private lemma gl2_heval :
    let IH := 𝓘(ℝ, GL2End)
    let νH : Dual ℝ (GroupLieAlgebra IH GL2Group) := gl2Eta
    let _ := Subgroup.quotientChartedSpaceOfIsClosed IH
      (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IH νH)
    have _ : IsManifold 𝓘(ℝ, Subgroup.QuotientModelSpace IH
        ((TauCeti.Lie.coadjointRepresentation ℝ IH GL2Group).stabilizer νH)) ∞
        (GL2Group ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IH GL2Group).stabilizer νH) :=
      Subgroup.isManifold_quotientOfIsClosed (I := IH)
        (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IH νH)
    let X₀ : GroupLieAlgebra IH GL2Group :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (1 : GL2End)).symm gl2E01
    let Y₀ : GroupLieAlgebra IH GL2Group :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (1 : GL2End)).symm gl2E10
    (coadjointOrbitSymplecticForm νH).eval₂ (QuotientGroup.mk 1)
      (mfderiv IH _ (QuotientGroup.mk :
        GL2Group → GL2Group ⧸
          (TauCeti.Lie.coadjointRepresentation ℝ IH GL2Group).stabilizer νH) 1 X₀)
      (mfderiv IH _ (QuotientGroup.mk :
        GL2Group → GL2Group ⧸
          (TauCeti.Lie.coadjointRepresentation ℝ IH GL2Group).stabilizer νH) 1 Y₀) = 1 := by
  intro IH νH instCH instMH X₀ Y₀
  have h1 := SmoothForm.eval₂_mpullback
    (QuotientGroup.mk :
      GL2Group → GL2Group ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IH GL2Group).stabilizer νH)
    (Subgroup.contMDiff_quotientMk (I := IH)
      (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IH νH))
    (coadjointOrbitSymplecticForm νH) 1 X₀ Y₀
  have h2 := congrArg (fun (σ : SmoothTwoForm IH GL2Group) ↦ σ.eval₂ 1 X₀ Y₀)
    (mpullback_quotientMk_coadjointOrbitSymplecticForm νH)
  have h3 : νH.leftInvariantKirillovForm.eval₂ 1 X₀ Y₀ = 1 := by
    have hmulX : mulInvariantVectorField X₀ (1 : GL2Group) = X₀ := by
      rw [mulInvariantVectorField,
        show (fun x : GL2Group ↦ (1 : GL2Group) * x) = id from funext one_mul, mfderiv_id]
      rfl
    have hmulY : mulInvariantVectorField Y₀ (1 : GL2Group) = Y₀ := by
      rw [mulInvariantVectorField,
        show (fun x : GL2Group ↦ (1 : GL2Group) * x) = id from funext one_mul, mfderiv_id]
      rfl
    rw [← hmulX, ← hmulY, νH.eval₂_leftInvariantKirillovForm_mulInvariantVectorField]
    exact gl2Eta_bracket_eq_one
  exact h1.symm.trans (h2.trans h3)

/-- Non-vacuity witness for smooth coadjoint-orbit symplectic manifolds and Proposition 1
(`coadjointOrbitSymplecticForm_isSymplectic`, `coadjointOrbitEquiv`, and
`coadjointOrbitSymplectomorphism`) on `H = GL_2(\mathbb{R})` and
`G = GL_2(\mathbb{R}) \times GL_2(\mathbb{R})` with `gl2Eta` (`\eta \neq 0`, non-abelian
`\mathfrak{gl}_2(\mathbb{R})` with `gl2Eta ⁅X_0, Y_0⁆ = 1`, nonzero KKS `2`-form evaluation at
the basepoint `[1]`, `.IsSymplectic` on both orbits, and smooth pullback equality). -/
theorem coadjointOrbitSymplectomorphism_nonvacuous :
    let IG := 𝓘(ℝ, GL2End).prod 𝓘(ℝ, GL2End)
    let IH := 𝓘(ℝ, GL2End)
    let νH : Dual ℝ (GroupLieAlgebra IH GL2Group) := gl2Eta
    let νG : Dual ℝ (GroupLieAlgebra IG (GL2Group × GL2Group)) :=
      TauCeti.Lie.groupLieAlgebraDualProdDualEquivDual ℝ IH GL2Group IH GL2Group (νH, 0)
    let _ := Subgroup.quotientChartedSpaceOfIsClosed IH
      (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IH νH)
    let _ := Subgroup.quotientChartedSpaceOfIsClosed IG
      (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IG νG)
    have _ : IsManifold 𝓘(ℝ, Subgroup.QuotientModelSpace IH
        ((TauCeti.Lie.coadjointRepresentation ℝ IH GL2Group).stabilizer νH)) ∞
        (GL2Group ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IH GL2Group).stabilizer νH) :=
      Subgroup.isManifold_quotientOfIsClosed (I := IH)
        (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IH νH)
    have _ : IsManifold 𝓘(ℝ, Subgroup.QuotientModelSpace IG
        ((TauCeti.Lie.coadjointRepresentation ℝ IG (GL2Group × GL2Group)).stabilizer νG)) ∞
        ((GL2Group × GL2Group) ⧸
          (TauCeti.Lie.coadjointRepresentation ℝ IG (GL2Group × GL2Group)).stabilizer νG) :=
      Subgroup.isManifold_quotientOfIsClosed (I := IG)
        (TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation IG νG)
    let X₀ : GroupLieAlgebra IH GL2Group :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (1 : GL2End)).symm gl2E01
    let Y₀ : GroupLieAlgebra IH GL2Group :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (1 : GL2End)).symm gl2E10
    νH ≠ 0 ∧ νG ≠ 0 ∧ ⁅X₀, Y₀⁆ ≠ 0 ∧
      (∀ y : GroupLieAlgebra IH GL2Group, νH y = νG (gl2Inl.groupLieAlgebraLieHom y)) ∧
      (∀ g : GL2Group × GL2Group, ∃ (h : GL2Group) (s : GL2Group × GL2Group),
        s ∈ (TauCeti.Lie.coadjointRepresentation ℝ IG (GL2Group × GL2Group)).stabilizer νG ∧
          g = gl2Inl h * s) ∧
      (∀ h : GL2Group,
        gl2Inl h ∈ (TauCeti.Lie.coadjointRepresentation ℝ IG (GL2Group × GL2Group)).stabilizer νG ↔
          h ∈ (TauCeti.Lie.coadjointRepresentation ℝ IH GL2Group).stabilizer νH) ∧
      (coadjointOrbitSymplecticForm νG).IsSymplectic ∧
      (coadjointOrbitSymplecticForm νH).IsSymplectic ∧
      (coadjointOrbitSymplecticForm νH).eval₂ (QuotientGroup.mk 1)
        (mfderiv IH _ (QuotientGroup.mk :
          GL2Group → GL2Group ⧸
            (TauCeti.Lie.coadjointRepresentation ℝ IH GL2Group).stabilizer νH) 1 X₀)
        (mfderiv IH _ (QuotientGroup.mk :
          GL2Group → GL2Group ⧸
            (TauCeti.Lie.coadjointRepresentation ℝ IH GL2Group).stabilizer νH) 1 Y₀) = 1 ∧
      (coadjointOrbitSymplecticForm νH).1 (QuotientGroup.mk 1) ≠ 0 ∧
      ∃ φ : (GL2Group ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IH GL2Group).stabilizer νH) ≃ₘ^∞⟮
          𝓘(ℝ, Subgroup.QuotientModelSpace IH
            ((TauCeti.Lie.coadjointRepresentation ℝ IH GL2Group).stabilizer νH)),
          𝓘(ℝ, Subgroup.QuotientModelSpace IG
            ((TauCeti.Lie.coadjointRepresentation ℝ IG
              (GL2Group × GL2Group)).stabilizer νG))⟯
          ((GL2Group × GL2Group) ⧸
            (TauCeti.Lie.coadjointRepresentation ℝ IG (GL2Group × GL2Group)).stabilizer νG),
        (∀ h : GL2Group, φ (QuotientGroup.mk h) = QuotientGroup.mk (gl2Inl h)) ∧
        SmoothForm.mpullback φ φ.contMDiff (coadjointOrbitSymplecticForm νG) =
          coadjointOrbitSymplecticForm νH := by
  intro IG IH νH νG instCH instCG instMH instMG X₀ Y₀
  have hbr : νH ⁅X₀, Y₀⁆ = 1 := gl2Eta_bracket_eq_one
  have hνH0 : νH ≠ 0 := by
    intro h
    rw [h, LinearMap.zero_apply] at hbr
    exact one_ne_zero hbr.symm
  have hνG0 : νG ≠ 0 := by
    intro h
    have h0 := gl2_hν ⁅X₀, Y₀⁆
    change νH ⁅X₀, Y₀⁆ = νG (gl2Inl.groupLieAlgebraLieHom ⁅X₀, Y₀⁆) at h0
    rw [h, LinearMap.zero_apply] at h0
    rw [h0] at hbr
    exact one_ne_zero hbr.symm
  have hXY0 : ⁅X₀, Y₀⁆ ≠ 0 := by
    intro h
    rw [h, map_zero] at hbr
    exact one_ne_zero hbr.symm
  have heval := gl2_heval
  have hform0 : (coadjointOrbitSymplecticForm νH).1 (QuotientGroup.mk 1) ≠ 0 := by
    intro h0
    have hval0 :
        (coadjointOrbitSymplecticForm νH).eval₂ (QuotientGroup.mk 1)
          (mfderiv IH _ (QuotientGroup.mk :
            GL2Group → GL2Group ⧸
              (TauCeti.Lie.coadjointRepresentation ℝ IH GL2Group).stabilizer νH)
            1 X₀)
          (mfderiv IH _ (QuotientGroup.mk :
            GL2Group → GL2Group ⧸
              (TauCeti.Lie.coadjointRepresentation ℝ IH GL2Group).stabilizer νH)
            1 Y₀) = 0 := by
      rw [SmoothBundleForm.eval₂_apply]
      exact congrArg
        (fun f : TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace IH
            ((TauCeti.Lie.coadjointRepresentation ℝ IH GL2Group).stabilizer νH))
            (QuotientGroup.mk 1 :
              GL2Group ⧸ (TauCeti.Lie.coadjointRepresentation ℝ IH GL2Group).stabilizer νH)
            [⋀^Fin 2]→L[ℝ] ℝ ↦
          f ![mfderiv IH _ (QuotientGroup.mk :
                GL2Group → GL2Group ⧸
                  (TauCeti.Lie.coadjointRepresentation ℝ IH GL2Group).stabilizer νH) 1 X₀,
              mfderiv IH _ (QuotientGroup.mk :
                GL2Group → GL2Group ⧸
                  (TauCeti.Lie.coadjointRepresentation ℝ IH GL2Group).stabilizer νH) 1 Y₀])
        h0
    rw [heval] at hval0
    exact one_ne_zero hval0
  exact ⟨hνH0, hνG0, hXY0, gl2_hν, gl2_hfac, gl2_hstab,
    coadjointOrbitSymplecticForm_isSymplectic νG,
    coadjointOrbitSymplecticForm_isSymplectic νH,
    heval, hform0,
    coadjointOrbitEquiv gl2Inl νG νH gl2_hν gl2_hfac gl2_hstab gl2_hcompl,
    fun h ↦ coadjointOrbitEquiv_mk gl2Inl νG νH gl2_hν gl2_hfac gl2_hstab gl2_hcompl h,
    coadjointOrbitSymplectomorphism gl2Inl νG νH gl2_hν gl2_hfac gl2_hstab gl2_hcompl⟩

end GL2Witness

end Papers.arxiv_2509_16169
